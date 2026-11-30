import GTAll.RaceKernel
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace GTAll.Clocks
open MeasureTheory ProbabilityTheory Real Set Finset

/-- Exact moment integral under the paper's rate-one physical clock. -/
theorem centered_clock_moment {u : ℝ} (hu : u<1) :
    Integrable (fun x => exp (u*(x-1))) lifetime ∧
      (∫ x,exp (u*(x-1)) ∂lifetime)=exp (-u)/(1-u) := by
  let a := exp (-u)/(1-u)
  have pos : 0<1-u := sub_pos.mpr hu
  have apos : 0<a := div_pos (exp_pos _) pos
  have density (x : ℝ) : exponentialPDF 1 x*ENNReal.ofReal (exp (u*(x-1)))=
      ENNReal.ofReal a*exponentialPDF (1-u) x := by
    by_cases hx : 0≤x
    · rw [exponentialPDF_of_nonneg hx,exponentialPDF_of_nonneg hx,←ENNReal.ofReal_mul (by positivity),
        ←ENNReal.ofReal_mul apos.le,one_mul,one_mul,←mul_assoc,show a*(1-u)=exp (-u) from div_mul_cancel₀ _ pos.ne',
        ←exp_add,←exp_add]
      congr 2; ring
    · simp [exponentialPDF_of_neg (lt_of_not_ge hx)]
  have val : (∫⁻ x,ENNReal.ofReal (exp (u*(x-1))) ∂lifetime)=ENNReal.ofReal a := by
    change (∫⁻ x,ENNReal.ofReal (exp (u*(x-1))) ∂volume.withDensity (exponentialPDF 1))=_
    rw [lintegral_withDensity_eq_lintegral_mul volume (f:=exponentialPDF 1) (g:=fun x : ℝ => ENNReal.ofReal (exp (u*(x-1)))) (measurable_exponentialPDFReal 1).ennreal_ofReal (by fun_prop)]
    change (∫⁻ x,exponentialPDF 1 x*ENNReal.ofReal (exp (u*(x-1))))=_
    simp_rw [density]
    have md : Measurable (exponentialPDF (1-u)) := (measurable_exponentialPDFReal (1-u)).ennreal_ofReal
    rw [lintegral_const_mul _ md,lintegral_exponentialPDF_eq_one pos,mul_one]
  have nonneg : 0≤ᵐ[lifetime] fun x => exp (u*(x-1)) := .of_forall (fun _ => (exp_pos _).le)
  constructor
  · exact ⟨(by fun_prop : Measurable (fun x : ℝ => exp (u*(x-1)))).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal nonneg).mpr (val ▸ ENNReal.ofReal_lt_top)⟩
  · rw [integral_eq_lintegral_of_nonneg_ae nonneg ((by fun_prop : Measurable (fun x : ℝ => exp (u*(x-1)))).aestronglyMeasurable),val,ENNReal.toReal_ofReal apos.le]

/-- A common signed quadratic bound for the log moment of a centered
    exponential, including negative weights. -/
theorem centered_clock_quadratic {u : ℝ} (small : |u|≤1/2) :
    (∫ x,exp (u*(x-1)) ∂lifetime)≤exp (2*u^2) := by
  have h : |u|<1 := by linarith
  have pos : 0<1-u := by linarith [le_abs_self u]
  have series := abs_log_sub_add_sum_range_le h 1
  have err : |u+log (1-u)|≤u^2/(1-|u|) := by simpa using series
  have quad : -(u+log (1-u))≤2*u^2 := by
    apply (neg_le_abs _).trans (err.trans _)
    apply (div_le_iff₀ (sub_pos.mpr h)).mpr
    nlinarith only [mul_nonneg (sq_nonneg u) (sub_nonneg.mpr small)]
  rw [(centered_clock_moment (by linarith : u<1)).2,←exp_log pos,←exp_sub]
  exact exp_le_exp.mpr (by linarith only [quad])

end GTAll.Clocks
