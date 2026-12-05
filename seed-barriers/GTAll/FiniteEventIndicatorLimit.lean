import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
namespace GTAll.Prescribed
open Filter Set MeasureTheory Topology

/-- Event probabilities converge along a countably generated filter when
membership eventually agrees almost surely. This specializes dominated
convergence to the constant upper bound one on a finite measure space. -/
theorem finite_event_probability_limit {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (L : Filter ι) [IsCountablyGenerated L] {A : Set Ω} {As : ι → Set Ω}
    (am : MeasurableSet A) (ms : ∀ i,MeasurableSet (As i))
    (stable : ∀ᵐ ω ∂P,∀ᶠ i in L,ω∈As i ↔ ω∈A) :
    Tendsto (fun i => P (As i)) L (𝓝 (P A)) := by
  simp_rw [← lintegral_indicator_one am,← lintegral_indicator_one (ms _)]
  apply tendsto_lintegral_filter_of_dominated_convergence (fun _ : Ω => (1:ENNReal))
  · exact Eventually.of_forall (fun i => measurable_const.indicator (ms i))
  · exact Eventually.of_forall (fun i => Eventually.of_forall (fun ω => by
      by_cases h : ω∈As i <;> simp [Set.indicator,h]))
  · simp
  · simpa only [Pi.one_def,tendsto_indicator_const_apply_iff_eventually] using stable
end GTAll.Prescribed
