import GTAll.ConditionalFamily
import GTAll.InitialSimplicity
import GTAll.SimpleGraphLaw

namespace GTAll.GraphPorts
open Finset MeasureTheory GTAll.Clocks GTAll.ClockQueue GTAll.Pairing GTAll.Enumeration
open scoped Classical Function
set_option autoImplicit false

private theorem membership {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ} (o : Fin n → V)
    (G : SimpleGraph V) (f : Fin n → Fin n) : f∈graphMates o G ↔
    Mate univ f ∧ SimpleEnds o f ∧ ∀ i j,G.Adj i j ↔ ∃ e,o e=i ∧ o (f e)=j := by
  classical
  simp [graphMates]

/-- The full physical graph-and-assignment event has exactly the uniform
    simple-graph mass times the unconditioned probability of simplicity.
    This equality also covers seed-dependent and threshold-dependent events. -/
theorem physical_graph_events (D : PairingInstance) [Nonempty (Fin (2*D.pairs))]
    [Fintype (DegreeGraphs D.owner)] [Nonempty (DegreeGraphs D.owner)]
    [MeasurableSpace (DegreeGraphs D.owner)] [DiscreteMeasurableSpace (DegreeGraphs D.owner)]
    {S : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
    (μ : Measure S) [IsProbabilityMeasure μ] (R : S → Fin D.vertices → ℕ)
    (seed : S → Finset (Fin D.vertices)) (bad : Set (S × DegreeGraphs D.owner)) :
    let P := clockProduct (2*D.pairs)
    let G := (PMF.uniformOfFintype (DegreeGraphs D.owner)).toMeasure
    (μ.prod P).real {w | ∃ g,(w.1,g)∈bad ∧
      pairMate (allPairs D.owner (R w.1) (seed w.1) D.pairs w.2)∈graphMates D.owner g.val}=
      D.simpleMass*(μ.prod G).real bad := by
  classical
  let E := Fin (2*D.pairs)
  let A := fun (g : DegreeGraphs D.owner) (s : S) => {w : E → ℝ |
    pairMate (allPairs D.owner (R s) (seed s) D.pairs w)∈graphMates D.owner g.val}
  have mate (g : DegreeGraphs D.owner) (f) (hf : f∈graphMates D.owner g.val) : Mate univ f := ((membership _ _ _).mp hf).1
  have events (g s) : A g s=⋃ f∈graphMates D.owner g.val,{w : E → ℝ |
      ∀ e∈allPairs D.owner (R s) (seed s) D.pairs w,f e.1=e.2} := by
    ext w
    obtain ⟨m,ok,cover⟩ := output_is_pairing D.owner (R s) (seed s) D.pairs rfl w
    simp only [Set.mem_iUnion,Set.mem_setOf_eq,exists_prop]
    constructor
    · intro h; exact ⟨_,h,ok⟩
    · rintro ⟨f,hf,agree⟩
      change pairMate (allPairs D.owner (R s) (seed s) D.pairs w)∈graphMates D.owner g.val
      rw [mate_unique cover m (mate g f hf) ok agree]; exact hf
  have meas (g s) : MeasurableSet (A g s) := by
    rw [events]; exact (graphMates D.owner g.val).measurableSet_biUnion (fun f _ => mate_event_measurable _ _ _ _ f)
  have separate (s) : Pairwise (Disjoint on fun g => A g s) := by
    intro g h neq
    apply Set.disjoint_left.mpr; intro w gw hw
    have ag := ((membership _ _ _).mp gw).2.2
    have ah := ((membership _ _ _).mp hw).2.2
    apply neq; apply Subtype.ext; ext i j; exact (ag i j).trans (ah i j).symm
  have mass (g s) : (clockProduct (2*D.pairs)).real (A g s)=D.simpleMass/(Fintype.card (DegreeGraphs D.owner):ℝ) := by
    rw [events]
    have num := matching_event_probability (reserveEnd D.owner (R s) (seed s)) (addMark D.owner (R s) (seed s))
      (reserve_valid D.owner (R s) (seed s)) D.pairs ∅ (graphMates D.owner g.val) rfl (mate g)
    change (clockProduct (2*D.pairs)).real _=_ at num
    apply num.trans
    rw [graph_mates_card]
    unfold PairingInstance.simpleMass
    rw [simple_mates_card,Nat.cast_mul,Nat.card_eq_fintype_card]
    have np : 0<(Fintype.card (DegreeGraphs D.owner):ℝ) := by positivity
    field_simp; ring
  exact family_transfer μ _ A meas separate mass bad

end GTAll.GraphPorts
