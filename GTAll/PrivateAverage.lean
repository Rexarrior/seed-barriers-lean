import GTAll.FourierBits
import Mathlib.Probability.Variance

namespace GTAll.Revealment

open Finset MeasureTheory ProbabilityTheory

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    (p : ι → ℝ) {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Expectation over independent biased bits and an arbitrary private probability space. -/
noncomputable def joint (μ : Measure Ω) (F : Bits ι → Ω → ℝ) :=
  expect p (fun b => ∫ v,F b v ∂μ)

omit [IsProbabilityMeasure μ] in
/-- Exchange the private integral with the exact weighted sum on the finite cube. -/
theorem joint_integral (F : Bits ι → Ω → ℝ) (hf : ∀ b,Integrable (F b) μ) :
    joint p μ F=∫ v,expect p (fun b => F b v) ∂μ := by
  simp only [joint,expect,integral_finset_sum _ (fun b _ => (hf b).const_mul (mass p b)),integral_const_mul]

theorem private_jensen (F : Bits ι → Ω → ℝ) (hf : ∀ b,MemLp (F b) 2 μ) (hp : ∀ b,0≤mass p b) :
    expect p (fun b => (∫ v,F b v ∂μ)^2)≤joint p μ (fun b v => (F b v)^2) := by
  apply sum_le_sum; intro b _
  apply mul_le_mul_of_nonneg_left _ (hp b)
  have pos := variance_nonneg (F b) μ
  rw [variance_def' (hf b)] at pos
  exact sub_nonneg.mp pos

omit [IsProbabilityMeasure μ] in
theorem joint_cauchy (U V : Bits ι → Ω → ℝ) (hu : ∀ b,MemLp (U b) 2 μ)
    (hv : ∀ b,MemLp (V b) 2 μ) (hp : ∀ b,0≤mass p b) :
    (joint p μ (fun b x => U b x*V b x))^2≤
      joint p μ (fun b x => (U b x)^2)*joint p μ (fun b x => (V b x)^2) := by
  let A := joint p μ (fun b x => (U b x)^2)
  let B := joint p μ (fun b x => U b x*V b x)
  let C := joint p μ (fun b x => (V b x)^2)
  have quad (s t : ℝ) : 0≤s^2*A+2*s*t*B+t^2*C := by
    have q (b : Bits ι) := integral_nonneg (μ:=μ) (fun x => sq_nonneg (s*U b x+t*V b x))
    have eq (b : Bits ι) : (∫ x,(s*U b x+t*V b x)^2 ∂μ)=
      s^2*(∫ x,(U b x)^2 ∂μ)+2*s*t*(∫ x,U b x*V b x ∂μ)+t^2*(∫ x,(V b x)^2 ∂μ) := by
      have prod : Integrable (fun x => U b x*V b x) μ := (hu b).integrable_mul (hv b)
      simp_rw [show ∀ a b : ℝ,(s*a+t*b)^2=s^2*a^2+2*s*t*(a*b)+t^2*b^2 by intros; ring]
      have h1 := (hu b).integrable_sq.const_mul (s^2)
      have h2 := prod.const_mul (2*s*t)
      have h3 := (hv b).integrable_sq.const_mul (t^2)
      have h12 : Integrable (fun x => s^2*(U b x)^2+2*s*t*(U b x*V b x)) μ := h1.add h2
      rw [integral_add h12 h3,integral_add h1 h2]
      simp only [integral_const_mul]
    have pos := sum_nonneg (s:=univ) (fun b _ => mul_nonneg (hp b) ((q b).trans_eq (eq b)))
    dsimp only [A,B,C,joint,expect]
    simpa only [mul_add,sum_add_distrib,mul_sum,mul_left_comm,mul_assoc,mul_comm] using pos
  have C0 : 0≤C := by simpa using quad 0 1
  have A0 : 0≤A := by simpa using quad 1 0
  change B^2≤A*C
  by_cases a : A=0
  · have pos := quad (-(C+1)) (2*B)
    rw [a] at pos ⊢
    nlinarith only [pos]
  · have pos := quad (-B) A
    have ap : 0<A := lt_of_le_of_ne A0 (Ne.symm a)
    apply le_of_mul_le_mul_left (a:=A) _ ap; nlinarith only [pos]

end GTAll.Revealment
