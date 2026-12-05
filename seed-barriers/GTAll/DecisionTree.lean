import GTAll.FourierBits

namespace GTAll.Revealment

open Finset

variable {ι : Type*} [DecidableEq ι]

/-- Decision trees model all terminating adaptive queries on a finite set of bits.
    Private randomness chooses the tree. Leaves are arbitrary outputs. -/
inductive Tree (ι α : Type*) where
  | stop (value : α)
  | query (i : ι) (next : Bool → Tree ι α)

def Tree.run {α : Type*} : Tree ι α → Bits ι → Finset ι × α
  | .stop a,_ => (∅,a)
  | .query i next,b => let r := (next (b i)).run b; (insert i r.1,r.2)

theorem cylinder {α : Type*} (T : Tree ι α) (b x : Bits ι)
    (h : ∀ i∈(T.run b).1,x i=b i) : T.run x=T.run b := by
  induction T with
  | stop a => rfl
  | query i next ih =>
    have xi : x i=b i := h i (mem_insert_self _ _)
    have r := ih (b i) (fun j hj => h j (mem_insert_of_mem hj))
    simp only [Tree.run,xi,r]

def splice (J : Finset ι) (b x : Bits ι) : Bits ι := fun i => if i∈J then b i else x i

theorem splice_run {α : Type*} (T : Tree ι α) (b x : Bits ι) :
    T.run (splice (T.run b).1 b x)=T.run b :=
  cylinder T b _ (fun _ h => if_pos h)

private def swap {α : Type*} (T : Tree ι α) (w : Bits ι × Bits ι) : Bits ι × Bits ι :=
  let J := (T.run w.1).1
  (splice J w.1 w.2,splice J w.2 w.1)

private theorem involutive {α : Type*} (T : Tree ι α) : Function.Involutive (swap T) := by
  rintro ⟨b,x⟩
  simp only [swap,splice_run]
  apply Prod.ext <;> funext i <;> by_cases h : i∈(T.run b).1 <;> simp [splice,h]

variable [Fintype ι]

theorem swap_mass (p : ι → ℝ) (J : Finset ι) (b x : Bits ι) :
    mass p (splice J b x)*mass p (splice J x b)=mass p b*mass p x := by
  simp only [mass,←prod_mul_distrib]
  apply prod_congr rfl; intro i _
  by_cases h : i∈J <;> simp [splice,h,mul_comm]

/-- Resampling every unread bit leaves the output fixed and the new input
    distributed according to the same biased product law. -/
theorem resample {α : Type*} (T : Tree ι α) (p : ι → ℝ)
    (g : Bits ι → ℝ) (h : α → ℝ) :
    expect p (fun b => h (T.run b).2 * expect p (fun x => g (splice (T.run b).1 b x))) =
    expect p (fun b => h (T.run b).2*g b)*expect p (fun _ => 1) := by
  let term (w : Bits ι × Bits ι) := mass p w.1*mass p w.2*h (T.run w.1).2*g w.1
  let e : Equiv.Perm (Bits ι × Bits ι) := ⟨swap T,swap T,involutive T,involutive T⟩
  have v (w : Bits ι × Bits ι) : term (e w)=mass p w.1*mass p w.2*h (T.run w.1).2*
      g (splice (T.run w.1).1 w.1 w.2) := by
    rcases w with ⟨b,x⟩
    change mass p (splice _ b x)*mass p (splice _ x b)*h (T.run (splice _ b x)).2*
      g (splice _ b x)=_
    rw [splice_run,swap_mass]
  have sum := Equiv.sum_comp e term
  change (∑ w,term (e w))=∑ w,term w at sum
  simp_rw [v] at sum
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at sum
  simp only [expect,mul_one,sum_mul,mul_sum]
  conv_rhs => rw [sum_comm]
  simpa only [term,mul_assoc,mul_left_comm,mul_comm] using sum

end GTAll.Revealment
