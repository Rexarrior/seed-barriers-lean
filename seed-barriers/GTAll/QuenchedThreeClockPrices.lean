import GTAll.QuenchedClockGateIntegration
namespace GTAll.Quenched
open Set MeasureTheory Filter Topology

/-- Add the three measured prices for the original one-trial disagreement,
first over a countable observation and then over continuous shared clocks. -/
theorem integrate_three_observed_clock_prices {E Ω : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]
    [MeasurableSpace Ω] (P : Measure E) [IsProbabilityMeasure P] (η : Measure Ω) [IsProbabilityMeasure η]
    (F U V W : E → Ω → ℝ)
    (uf : ∀ e,Measurable (U e)) (vf : ∀ e,Measurable (V e)) (wf : ∀ e,Measurable (W e))
    (ur : ∀ e ω,U e ω∈Icc (0:ℝ) 1) (vr : ∀ e ω,V e ω∈Icc (0:ℝ) 1) (wr : ∀ e ω,W e ω∈Icc (0:ℝ) 1)
    (non : ∀ e ω,0≤F e ω) (price : ∀ e ω,F e ω≤U e ω+V e ω+W e ω) :
    (∫ ω,∫ e,F e ω ∂P ∂η)≤(∫ ω,∫ e,U e ω ∂P ∂η)+(∫ ω,∫ e,V e ω ∂P ∂η)+(∫ ω,∫ e,W e ω ∂P ∂η) := by
  let avg (G : E → Ω → ℝ) := fun ω => ∫ e,G e ω ∂P
  have ints (G : E → Ω → ℝ) (gm : ∀ e,Measurable (G e)) (gr : ∀ e ω,G e ω∈Icc (0:ℝ) 1) :
      (∀ ω,Integrable (fun e => G e ω) P) ∧ Integrable (avg G) η := by
    let Y (z : E×Ω) := G z.1 z.2
    have ym : Measurable Y := (measurable_from_prod_countable (f:=fun z : Ω×E => Y (z.2,z.1)) gm).comp measurable_swap
    have yi : Integrable Y (P.prod η) := (integrable_const (1:ℝ)).mono' ym.aestronglyMeasurable
      (.of_forall (fun z => (Real.norm_of_nonneg (gr z.1 z.2).1).le.trans (gr z.1 z.2).2))
    exact ⟨fun ω => (integrable_const (1:ℝ)).mono' (measurable_of_countable _).aestronglyMeasurable
      (.of_forall (fun e => (Real.norm_of_nonneg (gr e ω).1).le.trans (gr e ω).2)),yi.integral_prod_right⟩
  have ui := ints U uf ur
  have vi := ints V vf vr
  have wi := ints W wf wr
  have row ω : avg F ω≤avg U ω+avg V ω+avg W ω := by
    have r := integral_mono_of_nonneg (μ:=P) (.of_forall (fun e => non e ω)) (((ui.1 ω).add (vi.1 ω)).add (wi.1 ω)) (.of_forall (fun e => price e ω))
    have a := integral_add ((ui.1 ω).add (vi.1 ω)) (wi.1 ω)
    simp only [Pi.add_apply] at a
    simpa only [avg,Pi.add_apply,a,integral_add (ui.1 ω) (vi.1 ω)] using r
  have all := integral_mono_of_nonneg (μ:=η) (.of_forall (fun ω => integral_nonneg (fun e => non e ω)))
    ((ui.2.add vi.2).add wi.2) (.of_forall row)
  have a := integral_add (ui.2.add vi.2) wi.2
  simp only [Pi.add_apply] at a
  simpa only [Pi.add_apply,a,integral_add ui.2 vi.2] using all
end GTAll.Quenched
