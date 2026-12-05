import GTAll.DeadlineFrozenEdges
import GTAll.DeadlineMeasurableWindow

namespace GTAll.Service
open MeasureTheory Finset GTAll.Marks GTAll.Quenched
open Classical
variable {V Ω : Type*} [Fintype V] [LinearOrder V] [MeasurableSpace Ω]

/-- Every original graph event after freezing the ordinary coordinates has
the free-edge and independent-clock product law. The event of the remaining
coordinates may constrain edges and clocks jointly. -/
theorem original_conditional_edges_clocks (N : ℕ) (r : V → ℕ) (μ : Measure Bool) [IsProbabilityMeasure μ]
    (κ : Measure Ω) [IsProbabilityMeasure κ] (A : Set (PairIndex (Ordinary r) → Bool))
    (U : Set ((↥(randomEdges (univ.filter (fun v => 2≤r v))) → Bool) × Ω)) (measU : MeasurableSet U) :
    let D := randomEdges (univ.filter (fun v => 2≤r v))
    let P := Measure.pi (fun _ : Address N V => μ)
    let B := Measure.pi (fun _ : ↥D => μ)
    let H := Measure.pi (fun _ : PairIndex (Ordinary r) => μ)
    (P.prod κ).real {x | (fun i => x.1 (inducedAddress N r i))∈A ∧
      ((fun e : ↥D => x.1 (.inl e.val)),x.2)∈U}=H.real A*(B.prod κ).real U := by
  let D := randomEdges (univ.filter (fun v => 2≤r v))
  let P := Measure.pi (fun _ : Address N V => μ)
  let B := Measure.pi (fun _ : ↥D => μ)
  let H := Measure.pi (fun _ : PairIndex (Ordinary r) => μ)
  let j (x : Address N V → Bool) := (fun i => x (inducedAddress N r i),fun e : ↥D => x (.inl e.val))
  let F := MeasurableEquiv.prodAssoc (α:=PairIndex (Ordinary r) → Bool) (β:=↥D → Bool) (γ:=Ω)
  let G := Prod.map j (id : Ω → Ω)
  have mj := measurable_of_countable j
  have mg : Measurable G := mj.prodMap measurable_id
  have law : P.map j=H.prod B := original_frozen_free_edge_law N r μ
  have ext : (P.prod κ).map G=(H.prod B).prod κ := by
    rw [show (P.prod κ).map G=(P.map j).prod (κ.map id) from (Measure.map_prod_map P κ mj measurable_id).symm,
      law,Measure.map_id]
  have joint : (P.prod κ).map (F ∘ G)=H.prod (B.prod κ) := by
    rw [←Measure.map_map F.measurable mg,ext]
    exact Measure.prodAssoc_prod
  change (P.prod κ).real ((F ∘ G) ⁻¹' (A ×ˢ U))=_
  rw [←map_measureReal_apply (F.measurable.comp mg) (MeasurableSet.of_discrete.prod measU),joint,measureReal_prod_prod]

end GTAll.Service
