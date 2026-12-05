import GTAll.QuenchedOriginalAtomClosureStatistic
namespace GTAll.ERCenter
open Finset Set MeasureTheory GTAll.Marks GTAll.Quenched GTAll.Service
open scoped Classical
set_option maxHeartbeats 1100000

/-- Joint mass at a full labelled observation, for the original threshold,
edge and seed trial. This identity also covers observations of mass zero.
The frozen terminal event still uses the complete physical bootstrap closure. -/
theorem original_terminal_observation_mass {n : ℕ}
    [MeasurableSpace (Finset (Fin n))] [DiscreteMeasurableSpace (Finset (Fin n))]
    (ν : Measure ℕ) (μ : Measure Bool) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (σ : Measure (Finset (Fin n))) [IsProbabilityMeasure σ] (b : ℕ)
    (r : Fin n → ℕ) (positive : ∀ v,0<r v) (H : SimpleGraph (Ordinary r)) :
    let P := (Measure.pi (fun _ : Fin n => ν)).prod (Measure.pi (fun _ : Address n (Fin n) => μ))
    let O := {z : ReferenceInput n | prefixObservation z=⟨r,H⟩}
    let D := randomEdges (univ.filter (fun v => 2≤r v))
    let Q := Measure.pi (fun _ : ↥D => μ)
    (σ.prod P).real {z | z.2∈O ∧ b≤(closure (graph z.2.2) z.2.1 z.1).card} =
      P.real O*(σ.prod Q).real {z | b≤(closure (graphFromObservation r H z.2) r z.1).card} :=
  original_closure_size_observation_mass ν μ σ (Ici b) r positive H
end GTAll.ERCenter
