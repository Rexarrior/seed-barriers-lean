import GTAll.DeadlineFrozenClockLaw
import GTAll.QueueSeededProductTransfer

namespace GTAll.Service
open Finset MeasureTheory GTAll.Quenched GTAll.Marks
open Classical
variable {V Y : Type*} [Fintype V] [LinearOrder V] [Fintype Y] [MeasurableSpace Y] [DiscreteMeasurableSpace Y]

/-- Disintegration of any early statistic on the original undirected graph
at a fixed threshold assignment. The integrand can depend arbitrarily on
the entire induced graph, on every unrevealed edge and on independent
auxiliary variables jointly. -/
theorem original_graph_integral_by_environment (N : ℕ) (r : V → ℕ) (μ : Measure Bool) [IsProbabilityMeasure μ]
    (κ : Measure Y) [IsProbabilityMeasure κ]
    (F : SimpleGraph (Ordinary r) → (↥(randomEdges (univ.filter (fun v => 2≤r v))) → Bool) → Y → ℝ) :
    let D := randomEdges (univ.filter (fun v => 2≤r v))
    let P := Measure.pi (fun _ : Address N V => μ)
    let H := Measure.pi (fun _ : PairIndex (Ordinary r) => μ)
    let B := Measure.pi (fun _ : ↥D => μ)
    (∫ z,F ((graph z.1).induce {v | r v=1}) (fun e => z.1 (.inl e.val)) z.2 ∂P.prod κ)=
      ∫ h,∫ b,∫ y,F (graphOfPairs h) b y ∂κ ∂B ∂H := by
  let D := randomEdges (univ.filter (fun v => 2≤r v))
  let P := Measure.pi (fun _ : Address N V => μ)
  let H := Measure.pi (fun _ : PairIndex (Ordinary r) => μ)
  let B := Measure.pi (fun _ : ↥D => μ)
  let j (x : Address N V → Bool) := ((fun i : PairIndex (Ordinary r) => x (inducedAddress N r i)),
    (fun e : ↥D => x (.inl e.val)))
  have graphEq (x : Address N V → Bool) : (graph x).induce {v | r v=1}=graphOfPairs (j x).1 := by
    ext u v
    constructor
    · intro adj
      exact ⟨adj.ne,(ordinary_induced_adj N r x u v adj.ne).mp adj⟩
    · rintro ⟨ne,on⟩
      exact (ordinary_induced_adj N r x u v ne).mpr on
  let G (z : (Address N V → Bool) × Y) := (j z.1,z.2)
  have law : (P.prod κ).map G=(H.prod B).prod κ := by
    rw [show (P.prod κ).map G=(P.map j).prod (κ.map id) from
      (Measure.map_prod_map P κ (measurable_of_countable j) measurable_id).symm,
      original_frozen_free_edge_law N r μ,Measure.map_id]
  let obs (z : ((PairIndex (Ordinary r) → Bool) × (↥D → Bool)) × Y) :=
    F (graphOfPairs z.1.1) z.1.2 z.2
  dsimp only
  simp_rw [graphEq]
  change (∫ z,obs (G z) ∂P.prod κ)=_
  rw [←integral_map (measurable_of_countable G).aemeasurable (measurable_of_countable obs).aestronglyMeasurable,law,
    integral_prod _ Integrable.of_finite,integral_prod _ Integrable.of_finite]

end GTAll.Service
