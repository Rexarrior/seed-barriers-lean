import GTAll.DeadlineFrozenClockLaw
import GTAll.CubeProbability

namespace GTAll.Service
open MeasureTheory Finset GTAll.Marks GTAll.Quenched GTAll.Revealment
open Classical
variable {V Ω : Type*} [Fintype V] [LinearOrder V] [MeasurableSpace Ω]

/-- Every frozen simple graph has a positive atom when the Bernoulli
parameter is strictly between zero and one. Uses only real edge pairs. -/
theorem every_frozen_graph_positive (r : V → ℕ) (G : SimpleGraph (Ordinary r)) {p : ℝ}
    (p₀ : 0<p) (p1 : p<1) :
    0<(Measure.pi (fun _ : PairIndex (Ordinary r) => coin p p1.le)).real {y | graphOfPairs y=G} := by
  let b (e : PairIndex (Ordinary r)) : Bool := decide (e.val∈G.edgeSet)
  have correct : graphOfPairs b=G := by
    ext u v
    constructor
    · rintro ⟨_,yes⟩
      exact G.mem_edgeSet.mp (of_decide_eq_true yes)
    · intro adj
      exact ⟨adj.ne,decide_eq_true (G.mem_edgeSet.mpr adj)⟩
  have support : ({b} : Set (PairIndex (Ordinary r) → Bool))⊆{y | graphOfPairs y=G} := by
    rintro y (rfl : y=b)
    exact correct
  apply lt_of_lt_of_le _ (measureReal_mono support)
  change 0<(cube (fun _ => p) (fun _ => ⟨p₀,p1⟩)).real {b}
  rw [cube_atom]
  apply prod_pos
  intro i _
  cases h : b i <;> simp [weight,p₀,sub_pos.mpr p1]

/-- Numerical conditional probability, at every prescribed induced graph:
the numerator is measured on all original graph bits and the original
independent durations and the denominator is strictly positive. -/
theorem conditional_on_actual_induced_graph (N : ℕ) (r : V → ℕ) (G : SimpleGraph (Ordinary r))
    {p : ℝ} (p₀ : 0<p) (p1 : p<1) (κ : Measure Ω) [IsProbabilityMeasure κ]
    (U : Set ((↥(randomEdges (univ.filter (fun v => 2≤r v))) → Bool) × Ω)) (mU : MeasurableSet U) :
    let P := Measure.pi (fun _ : Address N V => coin p p1.le)
    let D := randomEdges (univ.filter (fun v => 2≤r v))
    let B := Measure.pi (fun _ : ↥D => coin p p1.le)
    let matchG (x : Address N V → Bool) := (graph x).induce {v | r v=1}=G
    0<P.real {x | matchG x} ∧ (P.prod κ).real {x | matchG x.1 ∧ ((fun e : ↥D => x.1 (.inl e.val)),x.2)∈U}/
      P.real {x | matchG x}=(B.prod κ).real U := by
  let μ := coin p p1.le
  let A := {y | graphOfPairs y=G}
  let f (x : Address N V → Bool) (i : PairIndex (Ordinary r)) := x (inducedAddress N r i)
  let P := Measure.pi (fun _ : Address N V => μ)
  let H := Measure.pi (fun _ : PairIndex (Ordinary r) => μ)
  have eq (x : Address N V → Bool) : (graph x).induce {v | r v=1}=graphOfPairs (f x) := by
    ext u v
    constructor
    · intro adj
      exact ⟨adj.ne,(ordinary_induced_adj N r x u v adj.ne).mp adj⟩
    · rintro ⟨ne,on⟩
      exact (ordinary_induced_adj N r x u v ne).mpr on
  have den : P.real (f ⁻¹' A)=H.real A := by
    rw [←map_measureReal_apply (measurable_of_countable f) MeasurableSet.of_discrete,ordinary_pair_law N r μ]
  have pos : 0<H.real A := every_frozen_graph_positive r G p₀ p1
  have joint := original_conditional_edges_clocks N r μ κ A U mU
  dsimp only
  simp_rw [eq]
  change 0<P.real (f ⁻¹' A) ∧ _ / P.real (f ⁻¹' A)=_
  rw [den]
  refine ⟨pos,?_⟩
  rw [div_eq_iff pos.ne']
  exact joint.trans (mul_comm _ _)

end GTAll.Service
