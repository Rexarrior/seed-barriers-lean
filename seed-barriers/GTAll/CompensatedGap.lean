import GTAll.JumpIntegral

namespace GTAll.Clocks

open MeasureTheory intervalIntegral

/-- One exponential waiting gap with deterministic varying exponential tilt.
    The two terms are respectively the ring density before h and survival to h.
    Their sum is exactly one for every continuous tilt, including either sign. -/
theorem compensated_gap (rate h : ℝ) (tilt : ℝ → ℝ) (smooth : Continuous tilt) :
    let K := fun s : ℝ => Real.exp (-rate*(∫ x in (0:ℝ)..s,Real.exp (tilt x)-1))
    (∫ s in (0:ℝ)..h,rate*Real.exp (-rate*s)*Real.exp (tilt s)*K s)+Real.exp (-rate*h)*K h=1 := by
  let f := fun x : ℝ => Real.exp (tilt x)-1
  let F := fun s : ℝ => ∫ x in (0:ℝ)..s,f x
  let K := fun s : ℝ => Real.exp (-rate*F s)
  let Z := fun s : ℝ => Real.exp (-rate*s)*K s
  have cf : Continuous f := (Real.continuous_exp.comp smooth).sub continuous_const
  have deriv (s : ℝ) : HasDerivAt F (f s) s :=
    integral_hasDerivAt_right (cf.intervalIntegrable _ _) cf.aestronglyMeasurable.stronglyMeasurableAtFilter cf.continuousAt
  have ck : Continuous K := continuous_iff_continuousAt.mpr fun s => ((deriv s).const_mul (-rate)).exp.continuousAt
  let pay := fun s : ℝ => rate*Real.exp (-rate*s)*Real.exp (tilt s)*K s
  have cp : Continuous pay := by dsimp [pay]; fun_prop
  have dz (s : ℝ) : HasDerivAt Z (-pay s) s := by
    change HasDerivAt (fun u => Real.exp (-rate*u)*Real.exp (-rate*F u)) _ s
    convert (((hasDerivAt_id s).const_mul (-rate)).exp.mul (((deriv s).const_mul (-rate)).exp)) using 1
    dsimp [pay,K,f]; ring
  have identity := integral_eq_sub_of_hasDerivAt (a:=0) (b:=h) (f:=Z) (f':=fun s => -pay s)
    (fun s _ => dz s) (cp.neg.intervalIntegrable _ _)
  rw [intervalIntegral.integral_neg] at identity
  have z0 : Z 0=1 := by simp [Z,K,F]
  change (∫ s in (0:ℝ)..h,pay s)+Z h=1
  linarith

end GTAll.Clocks
