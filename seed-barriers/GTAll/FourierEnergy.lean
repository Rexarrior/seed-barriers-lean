import GTAll.RestrictedFourier

namespace GTAll.Revealment

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def gradient (p : ι → ℝ) (i : ι) (f : Bits ι → ℝ) (x : Bits ι) :=
  Real.sqrt (p i*(1-p i))*(f (Function.update x i true)-f (Function.update x i false))

theorem gradient_character (p : ι → ℝ) (hp : ∀ i,0<p i ∧ p i<1) (i : ι) (A : Finset ι) (x : Bits ι) :
    gradient p i (character p A) x=if i∈A then character p (A.erase i) x else 0 := by
  have e (B : Finset ι) (b : Bits ι) : character p B b=∏ k∈B, bit (p k) (b k) := by
    simp [character,Fintype.prod_ite_mem]
  have same (B : Finset ι) (miss : i∉B) (v : Bool) :
      character p B (Function.update x i v)=character p B x := by
    rw [e,e]; apply prod_congr rfl; intro k hk
    have ne : k≠i := fun eq => miss (eq ▸ hk)
    rw [Function.update_of_ne ne]
  by_cases h : i∈A
  · have i0 := (hp i).1
    have i1 := (hp i).2
    have den := Real.sqrt_pos.mpr (mul_pos i0 (sub_pos.mpr i1))
    have ch (v : Bool) : character p A (Function.update x i v)=bit (p i) v*character p (A.erase i) x := by
      rw [← same _ (not_mem_erase _ _) v,e,e,← mul_prod_erase A _ h,Function.update_self]
    rw [gradient,ch,ch,if_pos h]
    unfold bit
    generalize hs : Real.sqrt (p i*(1-p i))=s at den ⊢
    simp only [ite_true,Bool.false_eq_true,ite_false,zero_sub]; field_simp [den.ne']; ring
  · simp [gradient,same A h,h]

theorem gradient_synthesis (p : ι → ℝ) (hp : ∀ i,0<p i ∧ p i<1) (i : ι) (a : Finset ι → ℝ) (x : Bits ι) :
    gradient p i (synthesis p a) x=∑ A,a A*(if i∈A then character p (A.erase i) x else 0) := by
  simp_rw [← gradient_character p hp]
  simp only [gradient,synthesis,← sum_sub_distrib,mul_sum]
  apply sum_congr rfl; intro A _; ring

theorem gradient_norm (p : ι → ℝ) (hp : ∀ i,0<p i ∧ p i<1) (i : ι) (a : Finset ι → ℝ) :
    expect p (fun x => (gradient p i (synthesis p a) x)^2)=∑ A,if i∈A then (a A)^2 else 0 := by
  let f (A : Finset ι) (x : Bits ι) := if i∈A then character p (A.erase i) x else 0
  have cov (A B : Finset ι) : expect p (fun x => f A x*f B x)=if A=B ∧ i∈A then 1 else 0 := by
    by_cases ha : i∈A <;> by_cases hb : i∈B
    · have iff : A.erase i=B.erase i ↔ A=B := ⟨fun e => by
        simpa [insert_erase ha,insert_erase hb] using congrArg (insert i) e,fun h => h ▸ rfl⟩
      simp [f,ha,hb,orthogonality p hp,iff]
    · have ne : A≠B := fun e => hb (e ▸ ha)
      simp [f,ha,hb,ne,expect]
    · simp [f,ha,hb,expect]
    · simp [f,ha,hb,expect]
  calc
    _ = ∑ A,∑ B, a A*a B*expect p (fun x => f A x*f B x) := by
      simp only [gradient_synthesis p hp,sq,expect,mul_sum,sum_mul]
      rw [sum_comm (s:=univ (α:=Bits ι)) (t:=univ (α:=Finset ι))]
      apply sum_congr rfl; intro A _
      rw [sum_comm (s:=univ (α:=Bits ι)) (t:=univ (α:=Finset ι))]
      apply sum_congr rfl; intro B _
      apply sum_congr rfl; intro x _; dsimp [f]; ring
    _ = _ := by
      simp_rw [cov]; apply sum_congr rfl; intro A _
      by_cases h : i∈A <;> simp [h,sq]

theorem spectral_energy (p : ι → ℝ) (hp : ∀ i,0<p i ∧ p i<1) (f : Bits ι → ℝ) :
    (∑ i,expect p (fun x => (gradient p i f x)^2))=
    ∑ A,(A.card:ℝ)*(coefficient p f A)^2 := by
  let a := coefficient p f
  have e : synthesis p a=f := funext (fourier_inversion p hp f)
  calc
    _ = ∑ i,∑ A,if i∈A then a A^2 else 0 := by
      apply sum_congr rfl; intro i _
      rw [← gradient_norm p hp, e]
    _ = _ := by
      rw [sum_comm]; apply sum_congr rfl; intro A _
      simp [sum_ite_mem,a]

end GTAll.Revealment
