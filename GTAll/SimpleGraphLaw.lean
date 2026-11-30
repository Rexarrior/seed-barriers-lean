import GTAll.DegreeGraphs
import GTAll.ClockConditioning

namespace GTAll.GraphPorts

open Finset MeasureTheory GTAll.Pairing GTAll.Clocks
variable {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
variable (owner : Fin n → V)

noncomputable def graphMates (G : SimpleGraph V) : Finset (Fin n → Fin n) := by
  classical
  exact univ.filter (fun f => Mate univ f ∧ SimpleEnds owner f ∧
    ∀ i j,G.Adj i j ↔ ∃ e,owner e=i ∧ owner (f e)=j)

theorem graph_mates_card (G : DegreeGraphs owner) :
    (graphMates owner G.val).card=∏ i,(Fintype.card (Port owner i)).factorial := by
  classical
  have e : ↥(graphMates owner G.val) ≃ Fiber owner G.val :=
    Equiv.subtypeEquivRight (fun _ => by simp [graphMates])
  rw [←Fintype.card_coe,←Nat.card_eq_fintype_card,Nat.card_congr e]
  apply fiber_card
  intro i
  rw [←SimpleGraph.card_neighborSet_eq_degree,←Nat.card_eq_fintype_card]
  exact G.property i

theorem simple_mates_card :
    (simpleMates owner).card=Nat.card (DegreeGraphs owner)*(∏ i,(Fintype.card (Port owner i)).factorial) := by
  classical
  have e : ↥(simpleMates owner) ≃ SimpleFunctions owner :=
    Equiv.subtypeEquivRight (fun _ => by simp [simpleMates])
  rw [←Fintype.card_coe,←Nat.card_eq_fintype_card,Nat.card_congr e,simple_card]

/-- Exact reciprocal number of labeled degree graphs for each single graph
    after conditioning the actual adaptive pairing on simplicity. -/
theorem conditioned_graph_atom {H : Type*} (reserve : H → Finset (Fin n) → Fin n) (update : H → Fin n → Fin n → H)
    (valid : ∀ h S,S.Nonempty → reserve h S∈S) (k : ℕ) (h : H) (even : n=2*k)
    (G : DegreeGraphs owner) :
    let event := fun f => {w : Fin n → ℝ | ∀ e∈schedule reserve update k h (priorityList (Tuple.sort w)),f e.1=e.2}
    let P := Measure.pi (fun _ : Fin n => lifetime)
    P.real (⋃ f∈graphMates owner G.val,event f)/P.real (⋃ f∈simpleMates owner,event f)=1/(Nat.card (DegreeGraphs owner):ℝ) := by
  classical
  let A := graphMates owner G.val
  let B := simpleMates owner
  have am (f) (mem : f∈A) : Mate univ f := (show Mate univ f ∧ SimpleEnds owner f ∧ _ from (mem_filter.mp mem).2).1
  have bm (f) (mem : f∈B) : Mate univ f := (show Mate univ f ∧ SimpleEnds owner f from (mem_filter.mp mem).2).1
  have pos : 0<(∏ i,(Fintype.card (Port owner i)).factorial:ℕ) := prod_pos (fun _ _ => Nat.factorial_pos _)
  haveI : Nonempty (DegreeGraphs owner) := ⟨G⟩
  have num : 0<Nat.card (DegreeGraphs owner) := Nat.card_pos
  dsimp only
  rw [matching_event_probability reserve update valid k h _ even am,matching_event_probability reserve update valid k h _ even bm,
      graph_mates_card,simple_mates_card,Nat.cast_mul]
  have denom : (0:ℝ)<(Nat.doubleFactorial (2*k):ℝ)/n.factorial :=
    div_pos (by exact_mod_cast Nat.doubleFactorial_pos _) (by exact_mod_cast Nat.factorial_pos _)
  have pp : (0:ℝ)<(∏ i,(Fintype.card (Port owner i)).factorial:ℕ) := by exact_mod_cast pos
  have np : (0:ℝ)<Nat.card (DegreeGraphs owner) := by exact_mod_cast num
  field_simp; ring

end GTAll.GraphPorts
