import GTAll.QueueOrdinaryLabels
import GTAll.Closure
namespace GTAll.ERCenter
open Finset GTAll.Quenched
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The literal fixed sets for bootstrap on a positive threshold list.
Each threshold-one component closes under a hit from a member or an
external active vertex; all remaining targets use their actual neighbour count. -/
theorem closure_fixed_set_by_ordinary_components (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : V → ℕ) (positive : ∀ v,0<r v) (A : Finset V) :
    let H := G.induce {v | r v=1}
    step G r A=A ↔
      (∀ u v : Ordinary r,H.connectedComponentMk u=H.connectedComponentMk v →
        (u.val∈A ∨ ∃ w∈A,G.Adj w u.val) → v.val∈A) ∧
      ∀ v,2≤r v → r v≤(G.neighborFinset v∩A).card → v∈A := by
  intro H
  have enter (fixed : step G r A=A) (v : V) (h : r v≤(G.neighborFinset v∩A).card) : v∈A := by
    rw [←fixed]
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩)
  constructor
  · intro fixed
    have spread (u : Ordinary r) (w : V) (present : w∈A) (edge : G.Adj w u.val) : u.val∈A := by
      apply enter fixed
      rw [u.property]
      exact card_pos.mpr ⟨w,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr edge.symm,present⟩⟩
    have along {u v : Ordinary r} (path : H.Walk u v) : u.val∈A → v.val∈A := by
      induction path with
      | nil => exact id
      | cons edge tail ih => exact fun h => ih (spread _ _ h edge)
    refine ⟨?_,fun v _ => enter fixed v⟩
    intro u v same hit
    obtain ⟨path⟩ := SimpleGraph.ConnectedComponent.exact same
    apply along path
    rcases hit with h | ⟨w,hw,edge⟩
    · exact h
    · exact spread _ w hw edge
  · rintro ⟨ordinary,slow⟩
    apply Subset.antisymm _ (subset_step G r A)
    intro v hv
    rcases mem_union.mp hv with old | new
    · exact old
    · have qualified := (mem_filter.mp new).2
      by_cases one : r v=1
      · have nonempty : 0<(G.neighborFinset v∩A).card := by simpa only [one] using qualified
        obtain ⟨w,hw⟩ := card_pos.mp nonempty
        have h := mem_inter.mp hw
        exact ordinary ⟨v,one⟩ ⟨v,one⟩ rfl (Or.inr ⟨w,h.2,((G.mem_neighborFinset _ _).mp h.1).symm⟩)
      · exact slow v (by have := positive v; omega) qualified

/-- Every actual ordinary component reached by a seed or an active neighbour
is contained in the terminal closure on the original graph. -/
theorem ordinary_component_enters_closure (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : V → ℕ) (positive : ∀ v,0<r v) (S : Finset V) (u v : Ordinary r)
    (same : (G.induce {a | r a=1}).connectedComponentMk u=(G.induce {a | r a=1}).connectedComponentMk v)
    (hit : u.val∈closure G r S ∨ ∃ w∈closure G r S,G.Adj w u.val) : v.val∈closure G r S :=
  ((closure_fixed_set_by_ordinary_components G r positive (closure G r S)).mp (closure_fixed G r S)).1 u v same hit
end GTAll.ERCenter
