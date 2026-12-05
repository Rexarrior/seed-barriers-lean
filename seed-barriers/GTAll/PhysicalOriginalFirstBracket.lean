import GTAll.PhysicalFirstMarkedRace
namespace GTAll.Clocks
open MeasureTheory

/-- Both actual martingales on the original independent end array through the first reported pairing, including its winning mark. -/
theorem original_marked_clock_martingale_and_bracket {m : ℕ} (r : Fin (m+2)) (a : ℝ) (j : ℝ → ℝ)
    (cj : Continuous j) :
    let rate := (m:ℝ)+1
    let A (x : ℝ) := ∫ y in (0:ℝ)..x,rate*j y
    let V (x : ℝ) := ∫ y in (0:ℝ)..x,rate*(j y)^2
    let L (x : ℝ) := a-A x
    let H (x : ℝ) := L x+j x
    Martingale (fun (t : NNReal) w => censoredValue H L t (residualGap r w)) (firstMarkedRaceFiltration r) (clockProduct (m+2)) ∧
    Martingale (fun (t : NNReal) w => censoredValue (fun u => (H u)^2-V u)
      (fun u => (L u)^2-V u) t (residualGap r w)) (firstMarkedRaceFiltration r) (clockProduct (m+2)) := by
  intro rate A V L H
  have ca : Continuous (fun x => rate*j x) := continuous_const.mul cj
  have cv : Continuous (fun x => rate*(j x)^2) := continuous_const.mul (cj.pow 2)
  have prim (f : ℝ → ℝ) (cf : Continuous f) : Continuous (fun x : ℝ => ∫ y in (0:ℝ)..x,f y) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (intervalIntegral.integral_hasDerivAt_right (cf.intervalIntegrable 0 x)
      cf.aestronglyMeasurable.stronglyMeasurableAtFilter cf.continuousAt).continuousAt
  have cH : Continuous H := (continuous_const.sub (prim _ ca)).add cj
  have step := residual_clock_martingale_and_bracket m a j cj
  exact ⟨original_first_marked_martingale r H L cH step.1,
    original_first_marked_martingale r _ _ ((cH.pow 2).sub (prim _ cv)) step.2⟩
end GTAll.Clocks
