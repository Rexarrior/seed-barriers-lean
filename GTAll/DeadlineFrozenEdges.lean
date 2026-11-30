import GTAll.InducedGraphEvents
import GTAll.ServiceCoordinates

namespace GTAll.Service
open Finset MeasureTheory GTAll.Marks GTAll.Quenched
open Classical
variable {V : Type*} [Fintype V] [LinearOrder V]

/-- The non-loop addresses of the actual induced graph and all unrevealed
original edge bits are disjoint, including when an ordinary vertex is
incident to a free edge. The supplementary tapes are absent. -/
noncomputable def frozenEdgeEmbedding (N : ℕ) (r : V → ℕ) :
    (PairIndex (Ordinary r) ⊕ ↥(randomEdges (univ.filter (fun v => 2≤r v)))) ↪ Address N V := by
  let D := randomEdges (univ.filter (fun v => 2≤r v))
  let left := inducedAddress N r
  let right : ↥D ↪ Address N V := ⟨fun e => .inl e.val,fun _ _ eq => Subtype.ext (Sum.inl.inj eq)⟩
  have separate (i : PairIndex (Ordinary r)) (e : ↥D) : left i≠right e := by
    intro eq
    have same : i.val.map Subtype.val=e.val := Sum.inl.inj eq
    obtain ⟨v,slow,hit⟩ := (mem_filter.mp e.property).2.2
    rw [←same,Sym2.mem_map] at hit
    obtain ⟨u,_,rfl⟩ := hit
    have one := u.property
    have two := (mem_filter.mp slow).2
    omega
  refine ⟨Sum.elim left right,?_⟩
  rintro (i|e) (j|a) eq
  · exact congrArg Sum.inl (left.injective eq)
  · exact False.elim (separate i a eq)
  · exact False.elim (separate j e eq.symm)
  · exact congrArg Sum.inr (right.injective eq)

/-- Joint law of the exposed threshold-one adjacency vector and the
unrevealed edges, on the original unordered graph coordinates. -/
theorem original_frozen_free_edge_law (N : ℕ) (r : V → ℕ) (μ : Measure Bool) [IsProbabilityMeasure μ] :
    let D := randomEdges (univ.filter (fun v => 2≤r v))
    let P := Measure.pi (fun _ : Address N V => μ)
    let H := Measure.pi (fun _ : PairIndex (Ordinary r) => μ)
    let B := Measure.pi (fun _ : ↥D => μ)
    P.map (fun x => (fun i => x (inducedAddress N r i),fun e : ↥D => x (.inl e.val)))=H.prod B := by
  let D := randomEdges (univ.filter (fun v => 2≤r v))
  let I := PairIndex (Ordinary r) ⊕ ↥D
  let addr := frozenEdgeEmbedding N r
  let f (x : Address N V → Bool) (i : I) := x (addr i)
  let g := MeasurableEquiv.sumPiEquivProdPi (fun _ : I => Bool)
  have subset := independent_subset μ addr
  change (Measure.pi (fun _ : Address N V => μ)).map (g ∘ f)=_
  rw [←Measure.map_map g.measurable (measurable_of_countable f),subset]
  exact (measurePreserving_sumPiEquivProdPi (fun _ : I => μ)).map_eq

/-- Exact disintegration on any event of the actual induced graph for fixed
thresholds. For an atom of positive probability, dividing both sides by its
mass gives exactly the Bernoulli product law used in the deadline theorem. -/
theorem frozen_graph_event_times_free_event (N : ℕ) (r : V → ℕ) (μ : Measure Bool) [IsProbabilityMeasure μ]
    (event : SimpleGraph (Ordinary r) → Prop) (U : Set (↥(randomEdges (univ.filter (fun v => 2≤r v))) → Bool)) :
    let P := Measure.pi (fun _ : Address N V => μ)
    let B := Measure.pi (fun _ : ↥(randomEdges (univ.filter (fun v => 2≤r v))) => μ)
    let G (x : Address N V → Bool) := (graph x).induce {v | r v=1}
    P.real {x | event (G x) ∧ (fun e => x (.inl e.val))∈U}=
      P.real {x | event (G x)}*B.real U := by
  let D := randomEdges (univ.filter (fun v => 2≤r v))
  let P := Measure.pi (fun _ : Address N V => μ)
  let H := Measure.pi (fun _ : PairIndex (Ordinary r) => μ)
  let B := Measure.pi (fun _ : ↥D => μ)
  let f (x : Address N V → Bool) (e : PairIndex (Ordinary r)) := x (inducedAddress N r e)
  let j (x : Address N V → Bool) := (f x,fun e : ↥D => x (.inl e.val))
  let E := {y | event (graphOfPairs y)}
  have graph_eq (x : Address N V → Bool) : (graph x).induce {v | r v=1}=graphOfPairs (f x) := by
    ext u v
    constructor
    · intro h
      exact ⟨h.ne,(ordinary_induced_adj N r x u v h.ne).mp h⟩
    · rintro ⟨ne,on⟩
      exact (ordinary_induced_adj N r x u v ne).mpr on
  dsimp only
  simp_rw [graph_eq]
  change P.real (j ⁻¹' (E ×ˢ U))=P.real (f ⁻¹' E)*B.real U
  rw [←map_measureReal_apply (measurable_of_countable j) MeasurableSet.of_discrete,
    ←map_measureReal_apply (measurable_of_countable f) MeasurableSet.of_discrete,
    original_frozen_free_edge_law N r μ,ordinary_pair_law N r μ,measureReal_prod_prod]

end GTAll.Service
