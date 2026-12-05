import GTAll.PrescribedConditionedSurvival
import GTAll.PrescribedWindowTerminalNesting

namespace GTAll.Prescribed
open Finset MeasureTheory GTAll.Clocks GTAll.ClockQueue GTAll.ClockMargins GTAll.GraphPorts GTAll.Pairing
open Classical
set_option maxHeartbeats 900000

/-- On the physical port indexing a simple completed matching determines
a graph of exactly the prescribed degrees, even when the seed set is empty. -/
theorem completed_simple_iff_fits {n k : ℕ} [Nonempty (Fin (endCount k))] {j : Fin n → ℕ}
    (idx : Fin (endCount k) ≃ (Σ i,Fin (j i))) (z : ClockInput j) :
    let own := fun e => (idx e).1
    let f := pairMate (allPairs own z.1.2 z.1.1 k (originalTime idx z.2))
    z∈completedSimpleEvent idx ↔ ∃ g : DegreeGraphs own,f∈graphMates own g.val := by
  intro own f
  have m : Mate univ f := (output_is_pairing own z.1.2 z.1.1 k (endCount_eq k) (originalTime idx z.2)).1
  simp only [completedSimpleEvent,Set.mem_setOf_eq,dif_pos (inferInstance : Nonempty (Fin (endCount k)))]
  change SimpleEnds own f ↔ _
  constructor
  · intro s
    let fs : SimpleFunctions own := ⟨f,m,s⟩
    refine ⟨⟨graphOf own fs,graph_degree own fs⟩,?_⟩
    simp only [graphMates,mem_filter,mem_univ,true_and]
    exact ⟨m,s,fun _ _ => Iff.rfl⟩
  · rintro ⟨g,h⟩
    simp only [graphMates,mem_filter,mem_univ,true_and] at h
    exact h.2.1

/-- The probability of ignition on the uniformly sampled simple graph equals
the conditional probability of the corresponding event on the original
pairing exploration. The denominator here is that very same event of simplicity. -/
theorem simple_matching_ignition_probability {n k : ℕ} [Nonempty (Fin (endCount k))]
    [MeasurableSpace (Finset (Fin n))] [DiscreteMeasurableSpace (Finset (Fin n))]
    (j : Fin n → ℕ) (idx : Fin (endCount k) ≃ (Σ i,Fin (j i)))
    [Fintype (DegreeGraphs (fun e => (idx e).1))] [Nonempty (DegreeGraphs (fun e => (idx e).1))]
    [MeasurableSpace (DegreeGraphs (fun e => (idx e).1))] [DiscreteMeasurableSpace (DegreeGraphs (fun e => (idx e).1))]
    (ν : Fin n → Measure ℕ) [∀ i,IsProbabilityMeasure (ν i)] (a : Fin (n+1)) (target : ℕ) :
    let own := fun e => (idx e).1
    let ha : a.val≤Fintype.card (Fin n) := by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ a.isLt
    let P := inputLaw j ν a.val ha
    let fits (z : ClockInput j) (g : DegreeGraphs own) :=
      pairMate (allPairs own z.1.2 z.1.1 k (originalTime idx z.2))∈graphMates own g.val
    let hit := {z | ∃ g,fits z g ∧ target≤(graphTerminal g.val z.1.2 z.1.1).card}
    P.real (completedSimpleEvent idx)=GTAll.GraphPorts.mass own k ∧
      P.real hit=GTAll.GraphPorts.mass own k*prescribedIgnition j ν idx target a := by
  intro own ha P fits hit
  let μ := (seeds (V:=Fin n) a.val ha).prod (Measure.pi ν)
  have full := indexed_graph_transfer (endCount_eq k) j idx μ Prod.snd Prod.fst (Set.univ : Set (_ × DegreeGraphs own))
  have same : completedSimpleEvent idx={z | ∃ g,fits z g} := Set.ext fun z => completed_simple_iff_fits idx z
  refine ⟨?_,?_⟩
  · rw [same]; simpa only [Set.mem_univ,true_and,measureReal_univ_eq_one,mul_one] using full
  · let event := {x : (Finset (Fin n) × (Fin n → ℕ)) × DegreeGraphs own |
        target≤(graphTerminal x.2.val x.1.2 x.1.1).card}
    have eq := indexed_graph_transfer (endCount_eq k) j idx μ Prod.snd Prod.fst event
    have sameHit : hit={z : ClockInput j | ∃ g,(z.1,g)∈event ∧ fits z g} := by
      ext z
      simp only [hit,event,Set.mem_setOf_eq]
      apply exists_congr
      intro g
      exact and_comm
    rw [sameHit]
    exact eq
end GTAll.Prescribed
