import GTAll.ForcedEdgeLaw
import GTAll.RevealmentTheorem
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue

namespace GTAll.Energy

open Finset MeasureTheory ProbabilityTheory GTAll.Revealment

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def unitPhase (t w x : ℝ) : ℂ := Complex.exp (((t*x/w : ℝ) : ℂ)*Complex.I)

theorem phase_distance (t w x y : ℝ) :
    ‖unitPhase t w x-unitPhase t w y‖ ≤ |t*(x-y)/w| := by
  let F (s : ℝ) := Complex.exp ((s:ℂ)*Complex.I)
  have der (s : ℝ) : HasDerivAt F (F s*Complex.I) s := by
    simpa [F] using ((Complex.ofRealCLM.hasDerivAt (x:=s)).mul_const Complex.I).cexp
  have lip : LipschitzWith 1 F := lipschitzWith_of_nnnorm_deriv_le (fun s => (der s).differentiableAt)
    (fun s => NNReal.coe_le_coe.mp (by simp [(der s).deriv,F,Complex.norm_exp]))
  have h := lip.dist_le_mul (t*x/w) (t*y/w)
  simpa [unitPhase,F,dist_eq_norm,Real.norm_eq_abs,mul_sub,sub_div] using h

theorem phase_distance_cap (t w x y : ℝ) : ‖unitPhase t w x-unitPhase t w y‖ ≤ 2 := by
  have unit (z : ℝ) : ‖unitPhase t w z‖=1 := by simp [unitPhase,Complex.norm_exp]
  simpa [unit,one_add_one_eq_two] using norm_sub_le (unitPhase t w x) (unitPhase t w y)

theorem dirichlet_centered (p : ι → ℝ) (f : Bits ι → ℂ) (z : ℂ) :
    dirichlet p (fun b => f b-z)=dirichlet p f := by
  simp [dirichlet,sub_sub_sub_cancel_right]

theorem constant_phase_zero (p : ι → ℝ) (z : ℂ) :
    dirichlet p (fun _ => z) = 0 := by simp [dirichlet,GTAll.Revealment.expect]

/-- Use the very same seed distribution at both values of each edge.
    This holds for any probability law on finitely many seed labels. -/
theorem dirichlet_seed_average {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p : ι → ℝ) (hp : ∀ i,0<p i ∧ p i<1)
    (f : Bits ι → Ω → ℂ) :
    dirichlet p (fun b => ∫ s,f b s ∂μ) ≤ ∫ s,dirichlet p (fun b => f b s) ∂μ := by
  let jump (i : ι) (b : Bits ι) (s : Ω) :=
    f (Function.update b i true) s - f (Function.update b i false) s
  have bound (i : ι) (b : Bits ι) : ‖∫ s,jump i b s ∂μ‖^2 ≤ ∫ s,‖jump i b s‖^2 ∂μ := by
    have first := norm_integral_le_integral_norm (jump i b) (μ:=μ)
    have nn := norm_nonneg (∫ s,jump i b s ∂μ)
    have second := variance_nonneg (fun s => ‖jump i b s‖) μ
    have lp : MemLp (fun s => ‖jump i b s‖) 2 μ := (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).2 Integrable.of_finite
    rw [variance_def' lp] at second
    exact (pow_le_pow_left₀ nn first 2).trans (sub_nonneg.mp second)
  unfold dirichlet
  rw [integral_finset_sum _ (fun _ _ => Integrable.of_finite)]
  apply sum_le_sum
  intro i _
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hp i).1.le (sub_nonneg.mpr (hp i).2.le))
  have ex (b : Bits ι) :
      (∫ s,f (Function.update b i true) s ∂μ)-(∫ s,f (Function.update b i false) s ∂μ) =
      ∫ s,jump i b s ∂μ := (integral_sub Integrable.of_finite Integrable.of_finite).symm
  simp_rw [ex]
  rw [←joint_integral p (μ:=μ) (fun b s => ‖jump i b s‖^2) (fun _ => Integrable.of_finite)]
  exact expect_mono p hp (bound i)

end GTAll.Energy
