import GTAll.CompensatedGap
import GTAll.ClockSurvival

namespace GTAll.Clocks

open MeasureTheory ProbabilityTheory Set

/-- Exact expectation of one compensated multiplicative increment at the first
    ring or a fixed horizon, whichever comes earlier. The measure is the original
    exponential law of this gap at the given rate. -/
theorem gap_expectation {rate h : ℝ} (hr : 0<rate) (hh : 0≤h) (tilt : ℝ → ℝ) (smooth : Continuous tilt) :
    let K := fun s : ℝ => Real.exp (-rate*(∫ x in (0:ℝ)..s,Real.exp (tilt x)-1))
    (∫ s in Ioc 0 h,Real.exp (tilt s)*K s ∂expMeasure rate)+(expMeasure rate).real (Ioi h)*K h=1 := by
  let K := fun s : ℝ => Real.exp (-rate*(∫ x in (0:ℝ)..s,Real.exp (tilt x)-1))
  haveI := isProbabilityMeasureExponential hr
  have surv : (expMeasure rate).real (Ioi h)=Real.exp (-rate*h) := by
    rw [←compl_Iic,measureReal_compl measurableSet_Iic,←cdf_eq_real,measureReal_univ_eq_one]
    change 1-exponentialCDFReal rate h=_
    rw [exponentialCDFReal_eq hr]; simp [hh,neg_mul]
  have pdf (s : ℝ) (hs : s∈Ioc 0 h) : (exponentialPDF rate s).toReal=rate*Real.exp (-rate*s) := by
    rw [exponentialPDF_of_nonneg hs.1.le,ENNReal.toReal_ofReal (by positivity),neg_mul]
  have step : (∫ s in Ioc 0 h,Real.exp (tilt s)*K s ∂expMeasure rate)=
      ∫ s in (0:ℝ)..h,rate*Real.exp (-rate*s)*Real.exp (tilt s)*K s := by
    change (∫ s in Ioc 0 h,Real.exp (tilt s)*K s ∂volume.withDensity (exponentialPDF rate))=_
    rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀ (f:=exponentialPDF rate)
      (measurable_exponentialPDFReal rate).ennreal_ofReal.aemeasurable
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) _ measurableSet_Ioc,intervalIntegral.integral_of_le hh]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs; dsimp only; rw [pdf s hs,smul_eq_mul]; ring
  dsimp only; change (∫ s in Ioc 0 h,Real.exp (tilt s)*K s ∂expMeasure rate)+_=_
  rw [step,surv]
  exact compensated_gap rate h tilt smooth

end GTAll.Clocks
