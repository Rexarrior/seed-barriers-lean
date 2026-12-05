import GTAll.ClockInnovation

namespace GTAll.Clocks

open MeasureTheory ProbabilityTheory Set

/-- The factor of the original first-clock density for surviving competitors
    produces exactly the exponential law of rate m+1, divided by m+1. -/
theorem tilted_lifetime (m : ℕ) (A : Set ℝ) (ha : MeasurableSet A) :
    (∫⁻ t in A,ENNReal.ofReal (Real.exp (-(m:ℝ)*t)) ∂lifetime)=
      ENNReal.ofReal (((m:ℝ)+1)⁻¹)*expMeasure ((m:ℝ)+1) A := by
  let rate := (m:ℝ)+1
  have hp : 0<rate := by dsimp [rate]; positivity
  have pdf (t : ℝ) : exponentialPDF 1 t*ENNReal.ofReal (Real.exp (-(m:ℝ)*t))=
      ENNReal.ofReal rate⁻¹*exponentialPDF rate t := by
    by_cases ht : 0≤t
    · rw [exponentialPDF_of_nonneg ht,exponentialPDF_of_nonneg ht,←ENNReal.ofReal_mul (by positivity),
        ←ENNReal.ofReal_mul (inv_nonneg.mpr hp.le)]
      congr 1
      rw [one_mul,one_mul,←Real.exp_add,←mul_assoc,inv_mul_cancel₀ hp.ne',one_mul]
      congr 1; dsimp [rate]; ring
    · simp [exponentialPDF_of_neg (lt_of_not_ge ht)]
  change (∫⁻ t in A,ENNReal.ofReal (Real.exp (-(m:ℝ)*t)) ∂volume.withDensity (exponentialPDF 1))=
    ENNReal.ofReal rate⁻¹*(volume.withDensity (exponentialPDF rate)) A
  rw [setLIntegral_withDensity_eq_setLIntegral_mul volume (f:=exponentialPDF 1) (g:=fun t => ENNReal.ofReal (Real.exp (-(m:ℝ)*t))) ((measurable_exponentialPDFReal 1).ennreal_ofReal)
    (by fun_prop) ha,withDensity_apply _ ha]
  change (∫⁻ t in A,exponentialPDF 1 t*ENNReal.ofReal (Real.exp (-(m:ℝ)*t)))=_
  simp_rw [pdf]
  exact lintegral_const_mul _ ((measurable_exponentialPDFReal rate).ennreal_ofReal)

/-- Exact joint law on a designated winner, its time in an arbitrary measurable A,
    and the complete vector of remaining excess lifetimes in an arbitrary measurable B. -/
theorem exponential_race_kernel (m : ℕ) (A : Set ℝ) (B : Set (Fin m → ℝ)) (ha : MeasurableSet A) (hb : MeasurableSet B) :
    let P := Measure.pi (fun _ : Fin m => lifetime)
    (lifetime.prod P) {w : ℝ × (Fin m → ℝ) | w.1∈A ∧ (∀ i,w.1<w.2 i) ∧ (fun i => w.2 i-w.1)∈B}=
      ENNReal.ofReal (((m:ℝ)+1)⁻¹)*expMeasure ((m:ℝ)+1) A*P B := by
  let P := Measure.pi (fun _ : Fin m => lifetime)
  let W := {w : ℝ × (Fin m → ℝ) | w.1∈A ∧ ∀ i,w.1<w.2 i}
  have mw : MeasurableSet W := by
    have eq : W=Prod.fst ⁻¹' A ∩ ⋂ i : Fin m,{w : ℝ × (Fin m → ℝ) | w.1<w.2 i} := by ext; simp [W]
    rw [eq]
    exact (ha.preimage measurable_fst).inter (MeasurableSet.iInter fun i : Fin m =>
      measurableSet_lt measurable_fst ((measurable_pi_apply i).comp measurable_snd))
  have non : ∀ᵐ t ∂lifetime,0≤t := by
    rw [ae_iff]
    apply measure_mono_null (fun t h => le_of_not_ge h)
    change lifetime (Iic 0)=0
    exact (measureReal_eq_zero_iff).mp (by rw [←cdf_eq_real]; simpa [lifetime,exponentialCDFReal] using exponentialCDFReal_eq (r:=1) zero_lt_one 0)
  have win : (lifetime.prod P) W=ENNReal.ofReal (((m:ℝ)+1)⁻¹)*expMeasure ((m:ℝ)+1) A := by
    rw [Measure.prod_apply mw,←tilted_lifetime m A ha,←lintegral_indicator ha]
    apply lintegral_congr_ae
    filter_upwards [non] with t ht
    by_cases mem : t∈A
    · have eq : Prod.mk t ⁻¹' W={w | ∀ i : Fin m,t<w i} := by ext; simp [W,mem]
      rw [eq,indicator_of_mem mem,←ofReal_measureReal,all_survive m ht]
    · have eq : Prod.mk t ⁻¹' W=∅ := by ext; simp [W,mem]
      simp [eq,mem]
  have fac := winner_residuals m A B ha hb
  dsimp only at fac ⊢
  rw [←win]
  convert fac using 2
  ext w; simp [W,and_assoc]

end GTAll.Clocks
