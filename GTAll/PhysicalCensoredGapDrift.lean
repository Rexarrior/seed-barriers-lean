import GTAll.GapWealth
namespace GTAll.Clocks
open Set MeasureTheory ProbabilityTheory intervalIntegral

/-- Exact martingale balance tested on the event that the current inter-ring gap
has not ended by s. The right-censoring observation at s reveals precisely that
event about the remaining waiting time. J is the payoff at the ring, L is the
value while waiting. The gap is the actual exponential clock of positive rate. -/
theorem censored_gap_drift_balance {rate s t : ℝ} (positive : 0<rate)
    (hs : 0≤s) (st : s≤t) (J L : ℝ → ℝ) (cJ : Continuous J)
    (dL : ∀ x, HasDerivAt L (rate*(L x-J x)) x) :
    (∫ x in Ioc s t,J x ∂expMeasure rate)+(expMeasure rate).real (Ioi t)*L t
      =(expMeasure rate).real (Ioi s)*L s := by
  haveI := isProbabilityMeasureExponential positive
  let pay (x : ℝ) := rate*Real.exp (-rate*x)*J x
  let Z (x : ℝ) := Real.exp (-rate*x)*L x
  have cp : Continuous pay := by dsimp only [pay]; fun_prop
  have dz (x : ℝ) : HasDerivAt Z (-pay x) x := by
    change HasDerivAt (fun u : ℝ => Real.exp (-rate*u)*L u) _ x
    convert (((hasDerivAt_id x).const_mul (-rate)).exp.mul (dL x)) using 1
    dsimp [pay]; ring
  have integral := integral_eq_sub_of_hasDerivAt (a:=s) (b:=t) (f:=Z)
    (f':=fun u => -pay u) (fun u _ => dz u) (cp.neg.intervalIntegrable _ _)
  rw [intervalIntegral.integral_neg] at integral
  have surv (x : ℝ) (xp : 0≤x) : (expMeasure rate).real (Ioi x)=Real.exp (-rate*x) := by
    rw [←compl_Iic,measureReal_compl measurableSet_Iic,←cdf_eq_real,measureReal_univ_eq_one]
    change 1-exponentialCDFReal rate x=_
    rw [exponentialCDFReal_eq positive]; simp [xp,neg_mul]
  have density : (∫ x in Ioc s t,J x ∂expMeasure rate)=∫ x in s..t,pay x := by
    change (∫ x in Ioc s t,J x ∂volume.withDensity (exponentialPDF rate))=_
    rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀ (f:=exponentialPDF rate)
      (measurable_exponentialPDFReal rate).ennreal_ofReal.aemeasurable
      (.of_forall fun _ => ENNReal.ofReal_lt_top) _ measurableSet_Ioc,intervalIntegral.integral_of_le st]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    dsimp only
    rw [exponentialPDF_of_nonneg (hs.trans hx.1.le),ENNReal.toReal_ofReal (by positivity),smul_eq_mul]
    dsimp [pay]; ring_nf
  rw [density,surv t (hs.trans st),surv s hs]
  change (∫ x in s..t,pay x)+Z t=Z s
  linarith only [integral]

/-- Exact first and compensated second moment identities for the very same
waiting time. The carried martingale value a can be any real history value.
Taking j(x)=-2 exp(2*(start+x)) gives the actual free-end integrand. -/
theorem censored_gap_first_and_bracket {rate s t : ℝ} (rp : 0<rate)
    (hs : 0≤s) (st : s≤t) (a : ℝ) (j : ℝ → ℝ) (cj : Continuous j) :
    let A (x : ℝ) := ∫ y in (0:ℝ)..x,rate*j y
    let V (x : ℝ) := ∫ y in (0:ℝ)..x,rate*(j y)^2
    let L (x : ℝ) := a-A x
    let H (x : ℝ) := L x+j x
    let P := expMeasure rate
    ((∫ x in Ioc s t,H x ∂P)+P.real (Ioi t)*L t=P.real (Ioi s)*L s) ∧
      ((∫ x in Ioc s t,(H x)^2-V x ∂P)+P.real (Ioi t)*((L t)^2-V t)=
        P.real (Ioi s)*((L s)^2-V s)) := by
  intro A V L H P
  have ca : Continuous (fun x => rate*j x) := continuous_const.mul cj
  have cv : Continuous (fun x => rate*(j x)^2) := continuous_const.mul (cj.pow 2)
  have dA (x : ℝ) : HasDerivAt A (rate*j x) x :=
    integral_hasDerivAt_right (ca.intervalIntegrable _ _) ca.aestronglyMeasurable.stronglyMeasurableAtFilter ca.continuousAt
  have dV (x : ℝ) : HasDerivAt V (rate*(j x)^2) x :=
    integral_hasDerivAt_right (cv.intervalIntegrable _ _) cv.aestronglyMeasurable.stronglyMeasurableAtFilter cv.continuousAt
  have dL (x : ℝ) : HasDerivAt L (-(rate*j x)) x := by
    simpa only [L,zero_sub] using (hasDerivAt_const x a).sub (dA x)
  have cL : Continuous L := continuous_iff_continuousAt.mpr fun x => (dL x).continuousAt
  have cH : Continuous H := cL.add cj
  have cV : Continuous V := continuous_iff_continuousAt.mpr fun x => (dV x).continuousAt
  constructor
  · apply censored_gap_drift_balance rp hs st H L cH
    intro x
    convert dL x using 1
    dsimp only [H]; ring
  · apply censored_gap_drift_balance rp hs st _ _ ((cH.pow 2).sub cV)
    intro x
    convert ((dL x).pow 2).sub (dV x) using 1
    dsimp only [H]; ring
end GTAll.Clocks
