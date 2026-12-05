import GTAll.AnnealedGaussianTail
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace GTAll.GaussianLimit
open MeasureTheory ProbabilityTheory Filter Topology Set

/-- The continuity used for the strict sign of the queue at the limiting
Gaussian law. A moving half-line indicator converges off its single endpoint. -/
theorem continuous_standardCDF : Continuous standardCDF := by
  let ν := gaussianReal 0 1
  apply continuous_iff_seqContinuous.mpr
  intro u x hu
  let I (y : ℝ) := (Iic y).indicator (1 : ℝ → ℝ)
  have price (y : ℝ) : (∫ s,I y s ∂ν)=standardCDF y := integral_indicator_one measurableSet_Iic
  have atom : ν {x}=0 := gaussianReal_absolutelyContinuous (0:ℝ) one_ne_zero (measure_singleton x)
  have exc : ∀ᵐ s ∂ν,s≠x := by simpa [ae_iff] using atom
  have converge : ∀ᵐ s ∂ν,Tendsto (fun n => I (u n) s) atTop (𝓝 (I x s)) := by
    filter_upwards [exc] with s h
    rcases lt_or_gt_of_ne h with below|above
    · apply tendsto_const_nhds.congr'
      filter_upwards [hu.eventually (lt_mem_nhds below)] with n hn
      simp [I,below.le,hn.le]
    · apply tendsto_const_nhds.congr'
      filter_upwards [hu.eventually (gt_mem_nhds above)] with n hn
      simp [I,not_le_of_gt above,not_le_of_gt hn]
  have bd (n : ℕ) : ∀ᵐ s ∂ν,‖I (u n) s‖≤1 := .of_forall (fun s => by
    by_cases h : s≤u n <;> simp [I,h])
  have res := tendsto_integral_of_dominated_convergence (fun _ : ℝ => (1:ℝ))
    (fun n => ((measurable_const (a:=(1:ℝ))).indicator (measurableSet_Iic (a:=u n))).aestronglyMeasurable)
    (integrable_const (μ:=ν) 1) bd converge
  change Tendsto (fun n => ∫ s,I (u n) s ∂ν) atTop (𝓝 (∫ s,I x s ∂ν)) at res
  simpa only [price,Function.comp_def] using res

end GTAll.GaussianLimit
