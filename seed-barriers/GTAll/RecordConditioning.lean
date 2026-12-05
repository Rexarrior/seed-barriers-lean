import GTAll.ServiceRecord
import GTAll.ContactVariance

namespace GTAll.Energy

open Finset GTAll.Revealment
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def recordIndicator (I : Finset ι) (ref x : Bits ι) : ℝ :=
  if ∀ i∈I,x i=ref i then 1 else 0

/-- Conditional expectations on a specified attained adaptive record use
    the unchanged Bernoulli product law on every unread block. -/
theorem unread_factorization (I : Finset ι) (ref : Bits ι) {p : ℝ} (hp : 0<p) (h1 : p<1)
    (f : Bits ι → ℝ) (locality : ∀ x y,(∀ i∉I,x i=y i) → f x=f y) :
    GTAll.Revealment.expect (fun _ => p) (fun b => recordIndicator I ref b*f b) =
      GTAll.Revealment.expect (fun _ => p) (recordIndicator I ref) *
        GTAll.Revealment.expect (fun _ => p) f := by
  let g (b x : Bits ι) := recordIndicator I ref b*f x
  have stable (x : Bits ι) : recordIndicator I ref (GTAll.Energy.exterior Iᶜ x) = recordIndicator I ref x := by
    unfold recordIndicator
    congr 1
    apply propext
    constructor <;> intro a i hi <;> simpa [GTAll.Energy.exterior,splice,hi] using a i hi
  have loc (b x y : Bits ι) (same : ∀ i∈Iᶜ,x i=y i) : g b x=g b y := by
    change recordIndicator I ref b*f x=recordIndicator I ref b*f y
    rw [locality x y (fun i hi => same i (mem_compl.mpr hi))]
  have sep := integrate_incident Iᶜ (fun _ => p) (fun _ => ⟨hp,h1⟩) g loc
  have pull (c : ℝ) : GTAll.Revealment.expect (fun _ => p) (fun x => c*f x) =
      c*GTAll.Revealment.expect (fun _ => p) f := by
    simp only [GTAll.Revealment.expect,mul_sum]
    apply sum_congr rfl; intro x _; ring
  simp only [g,stable,pull] at sep
  rw [sep]
  unfold GTAll.Revealment.expect
  rw [sum_mul]
  apply sum_congr rfl; intro x _; ring

theorem record_positive (I : Finset ι) (ref : Bits ι) {p : ℝ} (hp : 0<p) (h1 : p<1) :
    0 < GTAll.Revealment.expect (fun _ => p) (recordIndicator I ref) := by
  have m : 0<mass (fun _ => p) ref := by
    apply prod_pos; intro i _; cases e : ref i <;> simp [weight,hp,sub_pos.mpr h1]
  apply m.trans_le
  have lower := single_le_sum (s:=univ) (f:=fun b : Bits ι => mass (fun _ => p) b*recordIndicator I ref b)
    (fun b _ => mul_nonneg (mass_nonnegative _ (fun _ => ⟨hp,h1⟩) b) (by unfold recordIndicator; split <;> norm_num))
    (mem_univ ref)
  simpa [recordIndicator,GTAll.Revealment.expect] using lower

theorem unread_conditional (I : Finset ι) (ref : Bits ι) {p : ℝ} (hp : 0<p) (h1 : p<1)
    (f : Bits ι → ℝ) (locality : ∀ x y,(∀ i∉I,x i=y i) → f x=f y) :
    GTAll.Revealment.expect (fun _ => p) (fun b => recordIndicator I ref b*f b) /
      GTAll.Revealment.expect (fun _ => p) (recordIndicator I ref) =
      GTAll.Revealment.expect (fun _ => p) f := by
  rw [unread_factorization I ref hp h1 f locality]
  field_simp [(record_positive I ref hp h1).ne']

end GTAll.Energy
