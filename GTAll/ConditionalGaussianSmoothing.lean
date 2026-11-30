import GTAll.AnnealedGaussianTail
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace GTAll.GaussianLimit
open MeasureTheory ProbabilityTheory Filter Topology Real Set

theorem real_characteristic_cosine (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    (charFun μ t).re=∫ x,cos (t*x) ∂μ := by
  let f (x : ℝ) := Complex.exp (((t*x:ℝ):ℂ)*Complex.I)
  have integ : Integrable f μ := (integrable_const (1:ℝ)).mono'
    ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)).aestronglyMeasurable)
    (.of_forall fun x => (Complex.norm_exp_ofReal_mul_I (t*x)).le)
  have re (x : ℝ) : (f x).re=cos (t*x) := by simp [f,Complex.exp_re]
  rw [charFun_apply_real]
  change (∫ x,Complex.exp ((t:ℂ)*x*Complex.I) ∂μ).re=_
  simp_rw [←Complex.ofReal_mul]
  change RCLike.re (∫ x,f x ∂μ)=_
  rw [←integral_re integ]
  apply integral_congr_ae
  exact .of_forall re

/-- Gaussian frequency averaging detects displacement from zero, with
no second moment or tightness hypothesis on the displacement law. -/
theorem gaussian_frequency_identity (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (∫ t,(charFun μ t).re ∂gaussianReal 0 1) = ∫ x,exp (-(x^2)/2) ∂μ := by
  let γ := gaussianReal 0 1
  have kernel : Integrable (fun z : ℝ × ℝ => cos (z.1*z.2)) (γ.prod μ) :=
    (integrable_const (1:ℝ)).mono' (continuous_cos.comp (continuous_fst.mul continuous_snd)).aestronglyMeasurable
      (.of_forall fun z => by rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨neg_one_le_cos _,cos_le_one _⟩)
  have response (x : ℝ) : ∫ t,cos (x*t) ∂γ=exp (-(x^2)/2) := by
    rw [←real_characteristic_cosine,show γ=gaussianReal 0 1 from rfl,charFun_gaussianReal]
    have eq : (x:ℂ)*(0:ℝ)*Complex.I-((1:NNReal):ℝ)*(x:ℂ)^2/2=((-(x^2)/2:ℝ):ℂ) := by push_cast; ring
    rw [eq,←Complex.ofReal_exp,Complex.ofReal_re]
  simp_rw [real_characteristic_cosine]
  rw [integral_integral_swap kernel]
  apply integral_congr_ae
  exact .of_forall (fun x => by simpa only [mul_comm] using response x)

theorem zero_displacement_of_characteristics (μ : ℕ → Measure ℝ) [∀ n,IsProbabilityMeasure (μ n)]
    (chars : ∀ t : ℝ,Tendsto (fun n => charFun (μ n) t) atTop (𝓝 1)) (ε : ℝ) (ep : 0<ε) :
    Tendsto (fun n => (μ n).real {x : ℝ | ε≤|x|}) atTop (𝓝 0) := by
  let γ := gaussianReal 0 1
  let K (x : ℝ) := exp (-(x^2)/2)
  let E := {x : ℝ | ε≤|x|}
  have gm : ∀ n, AEStronglyMeasurable (fun t => (charFun (μ n) t).re) γ := fun n =>
    (Complex.continuous_re.measurable.comp measurable_charFun).aestronglyMeasurable
  have bd (n : ℕ) : ∀ᵐ t ∂γ,‖(charFun (μ n) t).re‖≤1 := .of_forall fun t =>
    (Complex.abs_re_le_norm _).trans (norm_charFun_le_one _)
  have cv : ∀ᵐ t ∂γ,Tendsto (fun n => (charFun (μ n) t).re) atTop (𝓝 1) :=
    .of_forall fun t => Complex.continuous_re.continuousAt.tendsto.comp (chars t)
  have one := tendsto_integral_of_dominated_convergence (fun _ : ℝ => (1:ℝ)) gm (integrable_const 1) bd cv
  have g (n : ℕ) : (∫ t,(charFun (μ n) t).re ∂γ) = ∫ x,K x ∂μ n := gaussian_frequency_identity _
  simp only [g,integral_const,measureReal_univ_eq_one,one_smul] at one
  have denom : 0<1-K ε := by
    apply sub_pos.mpr
    apply exp_lt_one_iff.mpr
    nlinarith only [sq_pos_of_pos ep]
  have small := ((tendsto_const_nhds (x:=(1:ℝ))).sub one).div_const (1-K ε)
  simp only [sub_self,zero_div] at small
  apply squeeze_zero' (.of_forall fun _ => measureReal_nonneg) _ small
  apply Eventually.of_forall
  intro n
  have bounded (x : ℝ) : K x≤1 := exp_le_one_iff.mpr (by nlinarith only [sq_nonneg x])
  have intK : Integrable K (μ n) := (integrable_const (1:ℝ)).mono'
    (show Continuous K by dsimp [K]; fun_prop).aestronglyMeasurable
    (.of_forall fun x => by rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]; exact bounded x)
  have meas : MeasurableSet E := (isClosed_le continuous_const continuous_abs).measurableSet
  have pt (x : ℝ) : E.indicator (fun _ => 1-K ε) x≤1-K x := by
    by_cases hx : x∈E
    · rw [indicator_of_mem hx]
      have sq := pow_le_pow_left₀ ep.le (show ε≤|x| from hx) 2
      rw [sq_abs] at sq
      apply sub_le_sub_left
      apply exp_le_exp.mpr
      linarith
    · rw [indicator_of_not_mem hx]; exact sub_nonneg.mpr (bounded x)
  have pay := integral_mono ((integrable_const (μ:=μ n) (1-K ε)).indicator meas) ((integrable_const 1).sub intK) pt
  change (∫ x,E.indicator (fun _ => 1-K ε) x ∂μ n) ≤ ∫ x,1-K x ∂μ n at pay
  rw [integral_indicator meas,setIntegral_const,smul_eq_mul,integral_sub (integrable_const 1) intK,
    integral_const,measureReal_univ_eq_one,one_smul] at pay
  exact (le_div_iff₀ denom).mpr pay

end GTAll.GaussianLimit
