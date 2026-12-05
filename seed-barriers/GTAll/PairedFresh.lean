import GTAll.PairedReadRecord
import GTAll.MixedEdgePrefix

namespace GTAll.Service
open Finset GTAll.Revealment GTAll.Energy
variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]

/-- The already observed lower and upper records jointly leave exactly the
    still-live outgoing component blocks unread, including when a common
    source moved earlier in the upper order. -/
theorem free_in_both_records (M A : Model V C) (same : A.slow=M.slow ∧ A.component=M.component)
    (s : State V C) (l h : List (Bundle V C)) (e : Sym2 V) (u : V) (c : C)
    (unseenLow : u∉labels (l.foldl (appendBundle M) s).history)
    (unseenUp : u∉labels (h.foldl (appendBundle A) s).history)
    (liveLow : Disjoint (members M c) (labels (l.foldl (appendBundle M) s).history))
    (liveUp : Disjoint (members M c) (labels (h.foldl (appendBundle A) s).history)) :
    Disjoint (seenPairs M A s e l h) ((members M c).map (edgeAt u)) := by
  have part : members A c=members M c := by simp [members,same.2]
  have ll := unseen_component_row M _ u c unseenLow liveLow
  have uu := unseen_component_row A _ u c unseenUp (part ▸ liveUp)
  rw [part] at uu
  apply Finset.disjoint_left.mpr
  intro i hi row
  rcases mem_union.mp (mem_erase.mp hi).2 with low | high
  · exact Finset.disjoint_left.mp ll row low
  · exact Finset.disjoint_left.mp uu row high

omit [DecidableEq C] in
/-- The next winning slot depends on old incident coordinates only. No
    outgoing bits of its source need be inspected to determine whether this
    bundle is reached. -/
theorem winner_on_read (M : Model V C) (T : Finset V) (s : State V C) (x y : Edges V)
    (same : ∀ i∈readEdges M s.history,x i=y i) : winner M T x s=winner M T y s := by
  have eq (u : V) (slow : u∈M.slow) (fresh : u∉s.history.map Event.vertex) :
      parents M.threshold x s.history u=parents M.threshold y s.history u := by
    unfold parents
    congr 1
    apply List.filter_congr
    intro h hh
    have label : h.vertex∈labels s.history := List.mem_toFinset.mpr (List.mem_map.mpr ⟨h,hh,rfl⟩)
    have neq : u≠h.vertex := fun v => fresh (v ▸ List.mem_toFinset.mp label)
    apply same
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,fun diag => neq (Sym2.mk_isDiag_iff.mp diag),
      u,slow,Sym2.mem_mk_left _ _⟩,h.vertex,label,Sym2.mem_mk_right _ _⟩
  have cal : calendar M.slow M.seed T M.threshold M.delay x s.history =
        calendar M.slow M.seed T M.threshold M.delay y s.history := by
    unfold calendar
    apply biUnion_congr rfl; intro u _
    by_cases eligible : u∈M.slow ∧ u∉T ∧ u∉s.history.map Event.vertex
    · simp [proposal,birth,eligible,eq u eligible.1 eligible.2.2]
    · simp only [proposal,if_neg eligible]
  simp [winner,cal]

/-- On the upper pre-service record, use its representative assignment to
    compute the physical winning slot and its source. Values stored outside
    the observed set may be filled with zero. -/
theorem upper_slot_predictable (M A : Model V C) (s : State V C) (e : Sym2 V)
    (fuel k : ℕ) (b : Edges V) :
    let r := pairedRecord M A s e fuel k b
    let state := r.upper.foldl (appendBundle A) s
    winner A ∅ (Function.update b e true) state =
      winner A ∅ (Function.update r.observed e true) state := by
  apply winner_on_read
  intro i hi
  by_cases hit : i=e
  · subst i; simp
  · rw [Function.update_of_ne hit,Function.update_of_ne hit]
    symm
    exact if_pos (mem_erase.mpr ⟨hit,mem_union_right _ hi⟩)

end GTAll.Service
