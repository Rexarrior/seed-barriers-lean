import GTAll.AdaptiveTrace
import GTAll.PrescribedGraphTransfer
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

namespace GTAll.GraphPorts
open Finset GTAll.Clocks
set_option autoImplicit false

/-- An indexing of all physical ends exists for every graphical degree list.
    Its graph fibre is literally the original labelled degree class. -/
theorem original_port_index {n : ℕ} (deg : Fin n → ℕ)
    (graphical : ∃ G : SimpleGraph (Fin n),∀ v,Nat.card (G.neighborSet v)=deg v) :
    ∃ (k : ℕ) (idx : Fin (endCount k) ≃ (Σ i,Fin (deg i))),
    (endCount k=∑ i,deg i) ∧
    (∀ G : SimpleGraph (Fin n),(∀ i,Nat.card (G.neighborSet i)=Fintype.card (Port (fun e => (idx e).1) i)) ↔
      ∀ i,Nat.card (G.neighborSet i)=deg i) ∧
    Nonempty (DegreeGraphs (fun e => (idx e).1)) := by
  classical
  obtain ⟨G,h⟩ := graphical
  let k := G.edgeFinset.card
  have each (i : Fin n) : G.degree i=deg i := by
    rw [←SimpleGraph.card_neighborSet_eq_degree,←Nat.card_eq_fintype_card]; exact h i
  have even : endCount k=∑ i,deg i := by
    rw [endCount_eq,←G.sum_degrees_eq_twice_card_edges]
    exact sum_congr rfl (fun i _ => each i)
  let idx : Fin (endCount k) ≃ (Σ i,Fin (deg i)) :=
    Fintype.equivOfCardEq (by simpa only [Fintype.card_fin,Fintype.card_sigma] using even)
  have classes (H : SimpleGraph (Fin n)) :
      (∀ i,Nat.card (H.neighborSet i)=Fintype.card (Port (fun e => (idx e).1) i)) ↔
      ∀ i,Nat.card (H.neighborSet i)=deg i := by simp_rw [indexed_degree deg idx]
  exact ⟨k,idx,even,classes,⟨⟨G,(classes G).mpr h⟩⟩⟩

end GTAll.GraphPorts
