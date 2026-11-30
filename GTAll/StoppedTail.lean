import GTAll.StoppedScore
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

namespace GTAll.Clocks

open MeasureTheory Set
open scoped ENNReal

/-- Exponential tail of the score at any of the allowed stopping rules.
    This is the optional-stopping step prior to identifying a maximal event. -/
theorem optional_score_chernoff {stop : ℕ → Set ℝ} {deadline : ℕ → ℝ → ℝ} {r M θ sign e : ℝ}
    (ms : ∀ k,MeasurableSet (stop k)) (md : ∀ k,Measurable (deadline k))
    (nonneg : ∀ k t,0≤deadline k t) (cap : ∀ k t,t≤r → t+deadline k t≤r)
    (t0 : 0≤θ) (hsign : |sign|=1) (small : θ*(2*Real.exp (2*r))<3) (k : ℕ)
    (count : (endCount k:ℝ)≤M) {t : ℝ} (tr : t≤r) :
    (traceLaw k).real {p | let z := stoppedPoint stop deadline k t p
      e≤sign*(queueScore M z.1 z.2-queueScore M k t)}≤
      Real.exp (-θ*e+budgetRate θ (2*Real.exp (2*r)) M*(r-t)) := by
  let f := physicalTilt θ sign
  let K := budgetRate θ (2*Real.exp (2*r)) M
  let v := Real.exp (θ*e-K*(r-t))
  let Y := stoppedWealth f stop deadline k t
  have cf : Continuous f := by change Continuous (fun x : ℝ => -2*sign*θ*Real.exp (2*x)); fun_prop
  have mY : Measurable Y := (wealth_measurable cf ms md k).comp (measurable_const.prodMk measurable_id)
  have vp : 0<v := Real.exp_pos _
  have k0 : 0≤K := by
    have mp : 0≤M := (Nat.cast_nonneg _).trans count
    dsimp [K,budgetRate]; apply div_nonneg (by positivity) (by linarith)
  have inc : {p | let z := stoppedPoint stop deadline k t p
      e≤sign*(queueScore M z.1 z.2-queueScore M k t)}⊆{p | ENNReal.ofReal v≤Y p} := by
    intro p good
    let z := stoppedPoint stop deadline k t p
    change e≤sign*(queueScore M z.1 z.2-queueScore M k t) at good
    have endTime := (stop_time_bounds stop deadline nonneg cap k tr p).2
    apply le_trans _ (stopped_score_lower stop deadline nonneg cap t0 hsign small k count tr p)
    apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr _)
    change θ*e-K*(r-t)≤sign*θ*(queueScore M z.1 z.2-queueScore M k t)-K*(z.2-t)
    have time : K*(z.2-t)≤K*(r-t) := mul_le_mul_of_nonneg_left (sub_le_sub_right endTime _) k0
    linarith [mul_le_mul_of_nonneg_left good t0]
  have tail := meas_ge_le_lintegral_div (μ:=traceLaw k) mY.aemeasurable (ENNReal.ofReal_ne_zero_iff.mpr vp) ENNReal.ofReal_ne_top
  have mean := stopped_wealth_mean cf ms md nonneg k t
  change (∫⁻ p,Y p ∂traceLaw k)=1 at mean
  rw [mean] at tail
  apply (measureReal_mono inc).trans
  have finite : 1/ENNReal.ofReal v≠⊤ := by rw [one_div,ENNReal.inv_ne_top]; exact ENNReal.ofReal_ne_zero_iff.mpr vp
  apply (ENNReal.toReal_mono finite tail).trans_eq
  rw [ENNReal.toReal_div,ENNReal.toReal_one,ENNReal.toReal_ofReal vp.le,one_div]
  dsimp [v,K]; rw [←Real.exp_neg]; congr 1; ring

end GTAll.Clocks
