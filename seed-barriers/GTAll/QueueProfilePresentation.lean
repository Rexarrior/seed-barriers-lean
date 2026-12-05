import GTAll.QueueNativeStatisticPrice

namespace GTAll.Service
open Finset MeasureTheory GTAll.Quenched GTAll.Clocks GTAll.Path
open Classical

/-- An integral of the actual sample profile is independent of how Lean
enumerates the components of the same graph and decides component equality. -/
theorem component_profile_presentations {n : ℕ} (r : Fin n → ℕ) (H : SimpleGraph (Ordinary r))
    (i j : Fintype H.ConnectedComponent) (a b : DecidableEq H.ConnectedComponent)
    [MeasurableSpace (Finset (Fin n))] (μ : Measure (Finset (Fin n))) (p γ : ℝ) (f : ℕ) :
    (∫ S,running (@profileError _ _ i (@ordinaryBlock _ _ r H a) p γ S) f ∂μ)=
      ∫ S,running (@profileError _ _ j (@ordinaryBlock _ _ r H b) p γ S) f ∂μ := by
  cases Subsingleton.elim i j
  cases Subsingleton.elim a b
  rfl

end GTAll.Service
