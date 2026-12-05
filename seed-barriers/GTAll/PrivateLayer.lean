import GTAll.RevealmentProbability

namespace GTAll.Revealment

open Finset MeasureTheory

variable {ι Ω α : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

noncomputable def layerCoefficients (p : ι → ℝ) (j : ℕ) (f : Bits ι → ℝ) (A : Finset ι) :=
  if A.card=j then coefficient p f A else 0

noncomputable def layerWeight (p : ι → ℝ) (j : ℕ) (f : Bits ι → ℝ) :=
  ∑ A,(layerCoefficients p j f A)^2

theorem projection_pairing (p : ι → ℝ) (hp : ∀ i,0<p i ∧ p i<1) {j : ℕ} (hj : 0<j)
    (f : Bits ι → ℝ) :
    let a := layerCoefficients p j f
    let g := synthesis p a
    expect p (fun x => f x*g x)=layerWeight p j f ∧ expect p g=0 := by
  let a := layerCoefficients p j f
  have pair := parseval_pair p hp (coefficient p f) a
  simp_rw [fourier_inversion p hp] at pair
  refine ⟨pair.trans ?_,?_⟩
  · apply sum_congr rfl; intro A _
    by_cases h : A.card=j <;> simp [a,layerWeight,layerCoefficients,h,sq]
  · have expand : expect p (synthesis p a)=∑ A,a A*expect p (fun x => character p A x*character p ∅ x) := by
      simp only [expect,synthesis,character,mul_sum,Finset.not_mem_empty,ite_false,prod_const_one,mul_one]
      rw [sum_comm (s:=univ (α:=Bits ι)) (t:=univ (α:=Finset ι))]
      apply sum_congr rfl; intro A _; apply sum_congr rfl; intro x _; ring
    rw [expand]; simp [orthogonality p hp,a,layerCoefficients,hj.ne]

theorem private_layer_real {j : ℕ} (hj : 0<j) (p : ι → ℝ) (hp : ∀ i,0<p i ∧ p i<1)
    (T : Ω → Tree ι α) (Jm : ∀ b A,MeasurableSet {v | ((T v).run b).1=A})
    (h : α → ℝ) (lp : ∀ b,MemLp (fun v => h ((T v).run b).2) 2 μ) :
    let out := fun b v => h ((T v).run b).2
    let z := fun b => ∫ v,out b v ∂μ
    let mean := joint p μ out
    layerWeight p j z≤j*revealment p μ T*joint p μ (fun b v => (out b v-mean)^2) := by
  let out := fun b v => h ((T v).run b).2
  let z := fun b => ∫ v,out b v ∂μ
  let mean := joint p μ out
  let a := layerCoefficients p j z
  let g := synthesis p a
  let W := layerWeight p j z
  let J := fun (b : Bits ι) v => ((T v).run b).1
  let M := fun b v => expect p (fun x => g (splice (J b v) b x))
  let U := fun b v => out b v-mean
  let D := revealment p μ T
  have hU (b : Bits ι) : MemLp (U b) 2 μ := (lp b).sub (memLp_const _)
  have hM (b : Bits ι) : MemLp (M b) 2 μ :=
    finite_lookup (J b) (Jm b) (fun S => expect p (fun x => g (splice S b x)))
  have homog (A : Finset ι) (ne : A.card≠j) : a A=0 := if_neg ne
  have mass0 := mass_nonnegative p hp
  have res (v : Ω) : expect p (fun b => U b v*M b v)=expect p (fun b => U b v*g b) := by
    simpa only [expectation_one p hp,mul_one] using resample (T v) p g (fun o => h o-mean)
  have left := projection_pairing p hp hj z
  change expect p (fun x => z x*g x)=W ∧ expect p g=0 at left
  have center (b : Bits ι) : (∫ v,U b v*g b ∂μ)=(z b-mean)*g b := by
    rw [integral_mul_const]
    change (∫ v,out b v-mean ∂μ)*g b=_
    rw [integral_sub ((lp b).integrable one_le_two) (integrable_const _),integral_const]; simp [z,out]
  have cov : joint p μ (fun b v => U b v*M b v)=W := by
    rw [joint_integral p (fun b v => U b v*M b v) (fun b => (hU b).integrable_mul (hM b))]
    simp_rw [res]
    rw [← joint_integral p (fun b v => U b v*g b) (fun b => ((hU b).integrable one_le_two).mul_const _)]
    simp only [joint,expect,center,sub_mul,mul_sub,sum_sub_distrib]
    have iden : (∑ b,mass p b*(mean*g b))=mean*expect p g := by
      simp only [expect,mul_sum]; apply sum_congr rfl; intro b _; ring
    rw [iden,left.2,mul_zero,sub_zero]; exact left.1
  let m (A : Finset ι) (b : Bits ι) (v : Ω) : ℝ := if Disjoint A (J b v) then 0 else 1
  have hm (A : Finset ι) (b : Bits ι) : Integrable (m A b) μ :=
    (finite_lookup (J b) (Jm b) (fun S => if Disjoint A S then (0:ℝ) else 1)).integrable one_le_two
  have ei (A : Finset ι) : Integrable (fun v => expect p (fun b => m A b v)) μ :=
    integrable_finset_sum _ (fun b _ => (hm A b).const_mul _)
  have hcost : joint p μ (fun b v => (M b v)^2)≤∑ A,a A^2*joint p μ (m A) := by
    rw [joint_integral p _ (fun b => (hM b).integrable_sq)]
    have b := integral_mono (μ:=μ) (integrable_finset_sum _ (fun b _ => (hM b).integrable_sq.const_mul _))
      (integrable_finset_sum univ (fun A _ => (ei A).const_mul ((a A)^2)))
      (fun v => tree_layer hj p hp a homog (T v))
    refine b.trans_eq ?_
    rw [integral_finset_sum _ (fun A _ => (ei A).const_mul _)]
    apply sum_congr rfl; intro A _
    rw [integral_const_mul,joint_integral p _ (hm A)]
  have charge : (∑ A,a A^2*joint p μ (m A))≤j*D*W := by
    change _≤j*D*(∑ A,a A^2)
    rw [mul_sum]
    apply sum_le_sum; intro A _
    by_cases hd : A.card=j
    · have v := touched_probability (μ:=μ) p hp T Jm A
      rw [hd] at v
      change joint p μ (m A)≤j*D at v
      exact (mul_le_mul_of_nonneg_left v (sq_nonneg _)).trans_eq (mul_comm _ _)
    · simp [homog A hd]
  have cs := joint_cauchy p U M hU hM mass0
  rw [cov] at cs
  have up : 0≤joint p μ (fun b v => (U b v)^2) :=
    sum_nonneg (fun b _ => mul_nonneg (mass0 b) (integral_nonneg fun v => sq_nonneg _))
  have prod := cs.trans (mul_le_mul_of_nonneg_left (hcost.trans charge) up)
  change W≤j*D*joint p μ (fun b v => (U b v)^2)
  have w0 : 0≤W := sum_nonneg (fun A _ => sq_nonneg _)
  by_cases zero : W=0
  · rw [zero]; exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (revealment_nonneg ..)) up
  · apply le_of_mul_le_mul_right (a:=W) _ (lt_of_le_of_ne w0 (Ne.symm zero))
    nlinarith only [prod]

end GTAll.Revealment
