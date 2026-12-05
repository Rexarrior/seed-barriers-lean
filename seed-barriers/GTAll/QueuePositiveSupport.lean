import GTAll.QueueOriginalStatistic

namespace GTAll.Service
open Finset MeasureTheory GTAll.Quenched GTAll.Marks GTAll.Clocks

/-- Intersecting the genuine environment gate with the positive-threshold
support does not change the original queue expectation. No assumption on
the maximum threshold is needed. -/
theorem original_queue_positive_support (n N f : ℕ) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (pos : ∀ᵐ j ∂ν,0<j) (p w : ℝ) (edge : p<1)
    (k : ∀ r : Fin n → ℕ,SimpleGraph (Ordinary r) → ℕ) (kn : ∀ r H,k r H≤n)
    (o : ∀ r : Fin n → ℕ,∀ H : SimpleGraph (Ordinary r),EarlyServiceOrders r H)
    (gate : ∀ r : Fin n → ℕ,Set (SimpleGraph (Ordinary r))) :
    originalQueueExpectation n N f ν p w edge k kn o gate=
      originalQueueExpectation n N f ν p w edge k kn o (fun r => {H | (∀ v,0<r v) ∧ H∈gate r}) := by
  have good : ∀ᵐ r ∂Measure.pi (fun _ : Fin n => ν),∀ v,0<r v := by
    apply ae_all_iff.mpr
    intro v
    exact (Measure.tendsto_eval_ae_ae (μ:=fun _ : Fin n => ν) (i:=v)).eventually pos
  unfold originalQueueExpectation
  apply integral_congr_ae
  filter_upwards [good] with r hr
  have sets : {H : SimpleGraph (Ordinary r) | (∀ v,0<r v) ∧ H∈gate r}=gate r :=
    Set.ext (fun H => ⟨fun h => h.2,fun h => ⟨hr,h⟩⟩)
  dsimp only
  rw [sets]

end GTAll.Service
