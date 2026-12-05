import GTAll.EnumerationPartialMatchingOdds
import GTAll.DegreeGraphs
namespace GTAll.Enumeration
open Set MeasureTheory GTAll.Pairing GTAll.GraphPorts GTAll.Clocks
open scoped Function Classical
private theorem uniformAtomCount {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] (A : Set Ω) [Fintype A] :
    (PMF.uniformOfFintype Ω).toMeasure.real A=(Fintype.card A:ℝ)/Fintype.card Ω := by
  rw [measureReal_def,PMF.toMeasure_uniformOfFintype_apply A MeasurableSet.of_discrete,ENNReal.toReal_div]
  simp

/-- On any labelled port set, a bad event in the uniform simple graph
times the true simplicity probability is paid once by any pairing event
containing every pairing realization of those graphs. -/
theorem original_uniform_graph_event_price {E V : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    [Nonempty (Perfect E)] [MeasurableSpace (Perfect E)] [DiscreteMeasurableSpace (Perfect E)]
    (owner : E → V) [Fintype (DegreeGraphs owner)] [Nonempty (DegreeGraphs owner)]
    [MeasurableSpace (DegreeGraphs owner)] [DiscreteMeasurableSpace (DegreeGraphs owner)]
    (bad : Set (DegreeGraphs owner)) (cost : Set (Perfect E))
    (implies : ∀ G∈bad,∀ f : Fiber owner G.val,(⟨f.val,f.property.1⟩ : Perfect E)∈cost) :
    let P := (PMF.uniformOfFintype (Perfect E)).toMeasure
    let Q := (PMF.uniformOfFintype (DegreeGraphs owner)).toMeasure
    Q.real bad*P.real {f : Perfect E | SimpleEnds owner f.val}≤P.real cost := by
  classical
  intro P Q
  let S := {f : Perfect E | SimpleEnds owner f.val}
  let D (G : DegreeGraphs owner) := {f : Perfect E | SimpleEnds owner f.val ∧
    ∀ i j,G.val.Adj i j ↔ ∃ e,owner e=i ∧ owner (f.val e)=j}
  let M := ∏ i,(Fintype.card (Port owner i)).factorial
  have mass (G : DegreeGraphs owner) : P.real (D G)=(M:ℝ)/Fintype.card (Perfect E) := by
    let e : ↥(D G) ≃ Fiber owner G.val := {
      toFun := fun x => ⟨x.val.val,x.val.property,x.property.1,x.property.2⟩
      invFun := fun x => ⟨⟨x.val,x.property.1⟩,x.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    have count : Fintype.card (D G)=M := by
      rw [←Nat.card_eq_fintype_card,Nat.card_congr e]
      apply fiber_card
      intro i
      rw [←SimpleGraph.card_neighborSet_eq_degree,←Nat.card_eq_fintype_card]
      exact G.property i
    rw [uniformAtomCount,count]
  have sep : Pairwise (Disjoint on D) := by
    intro H G ne
    apply Set.disjoint_left.mpr
    intro f h g
    apply ne
    apply Subtype.ext
    ext i j
    exact (h.2 i j).trans (g.2 i j).symm
  have all : S=⋃ G,D G := by
    ext f
    constructor
    · intro hs
      let u : SimpleFunctions owner := ⟨f.val,f.property,hs⟩
      exact mem_iUnion.mpr ⟨⟨graphOf owner u,graph_degree owner u⟩,hs,fun _ _ => Iff.rfl⟩
    · intro h
      obtain ⟨_,ok⟩ := mem_iUnion.mp h
      exact ok.1
  have cover : (⋃ G : ↥bad,D G.val)⊆cost := by
    intro f h
    obtain ⟨G,hs,edges⟩ := mem_iUnion.mp h
    exact implies G.val G.property ⟨f.val,f.property,hs,edges⟩
  have ss : P.real S=(Fintype.card (DegreeGraphs owner):ℝ)*((M:ℝ)/Fintype.card (Perfect E)) := by
    rw [all,measureReal_iUnion_fintype sep (fun _ => MeasurableSet.of_discrete)]
    simp only [mass,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have each : Pairwise (Disjoint on fun G : ↥bad => D G.val) :=
    fun _ _ diff => sep (fun h => diff (Subtype.ext h))
  have costBound := measureReal_mono (μ:=P) cover (measure_ne_top _ _)
  rw [measureReal_iUnion_fintype each (fun _ => MeasurableSet.of_discrete)] at costBound
  simp only [mass,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at costBound
  change Q.real bad*P.real S≤_
  rw [ss,uniformAtomCount]
  have pos : (Fintype.card (DegreeGraphs owner):ℝ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  convert costBound using 1
  field_simp
  ring
end GTAll.Enumeration
