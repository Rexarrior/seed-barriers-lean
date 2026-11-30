import GTAll.PhysicalUnread
import GTAll.UnreadDiscrepancy

namespace GTAll.Service
open Finset
variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]

omit [DecidableEq C] in
/-- Neither endpoint of this edge has sent a mark in the history. Flipping
    it cannot change any currently scheduled time or the identity of the
    selected next source, even before revealing that source's outgoing row. -/
theorem pending_before_edge (M : Model V C) (T : Finset V) (b : Edges V) (s : State V C)
    (u w : V) (freshU : u∉labels s.history) (freshW : w∉labels s.history) :
    winner M T (Function.update b s(u,w) true) s =
      winner M T (Function.update b s(u,w) false) s := by
  have parentsEq (v : V) : parents M.threshold (Function.update b s(u,w) true) s.history v =
      parents M.threshold (Function.update b s(u,w) false) s.history v := by
    unfold parents
    congr 1
    apply List.filter_congr
    intro a ha
    have used : a.vertex∈labels s.history := List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,ha,rfl⟩)
    have ne : s(v,a.vertex) ≠ s(u,w) := by
      intro eq
      rcases Sym2.eq_iff.mp eq with ⟨_,h⟩ | ⟨_,h⟩
      · exact freshW (h ▸ used)
      · exact freshU (h ▸ used)
    simp [Function.update_of_ne ne]
  have cal : calendar M.slow M.seed T M.threshold M.delay (Function.update b s(u,w) true) s.history =
        calendar M.slow M.seed T M.threshold M.delay (Function.update b s(u,w) false) s.history := by
    unfold calendar
    apply biUnion_congr rfl; intro v _
    simp [proposal,birth,parentsEq v]
  simp [winner,cal]

theorem trace_cut_fuel (M : Model V C) (T : Finset V) (blocked : Finset C) (b : Edges V)
    (s : State V C) (f k : ℕ) (inside : k ≤ f) :
    bundles M T blocked b k s=(bundles M T blocked b f s).take k := by
  induction k generalizing f s with
  | zero => simp [bundles]
  | succ k ih =>
    cases f with
    | zero => omega
    | succ f =>
      simp only [bundles]
      split
      · simp
      · rename_i q _
        exact congrArg (List.cons q) (ih _ _ (by omega))

/-- Comparing two actual prefixes through the last instant before either
    endpoint transmits. The next source is shared on both forced graphs;
    only its outgoing bundle may differ. -/
theorem untouched_prefix_then_winner (M : Model V C) (g : Geometry M) (T : Finset V)
    (blocked : Finset C) (b : Edges V) (s : State V C) (f : ℕ) (u w : V)
    (P : List (Bundle V C)) (pref : P <+: bundles M T blocked (Function.update b s(u,w) false) f s)
    (freshU : u∉labels (P.foldl (appendBundle M) s).history)
    (freshW : w∉labels (P.foldl (appendBundle M) s).history) :
    P <+: bundles M T blocked (Function.update b s(u,w) true) f s ∧
      winner M T (Function.update b s(u,w) true) (P.foldl (appendBundle M) s) =
        winner M T (Function.update b s(u,w) false) (P.foldl (appendBundle M) s) := by
  let e := s(u,w)
  have len := pref.length_le.trans (bundles_length M T blocked (Function.update b e false) f s)
  have low : bundles M T blocked (Function.update b e false) P.length s=P := by
    rw [trace_cut_fuel M T blocked _ _ f _ len]
    obtain ⟨tail,eq⟩ := pref
    rw [←eq,List.take_left]
  have free : e∉readEdges M (P.foldl (appendBundle M) s).history := by
    intro h
    obtain ⟨z,hz,pair⟩ := (mem_filter.mp h).2
    rcases Sym2.mem_iff.mp pair with rfl | rfl
    · exact freshU hz
    · exact freshW hz
  have upper := force_unread_same_trace M g T blocked b e P.length s (by simpa [low] using free)
  rw [low,trace_cut_fuel M T blocked _ _ f _ len] at upper
  refine ⟨upper ▸ List.take_prefix _ _,pending_before_edge M T b _ u w freshU freshW⟩

end GTAll.Service
