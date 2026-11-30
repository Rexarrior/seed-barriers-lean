import GTAll.ServiceHistory

namespace GTAll.Service

open Finset
variable {V C : Type*} [LinearOrder V] [DecidableEq C]

/-- Discard the whole overshooting last bundle, including when its first vertex
    is nonordinary. An initialization which already overshoots gives no candidates. -/
def candidateHistory (M : Model V C) (s : State V C) (bs : List (Bundle V C)) :
    List (Event V) :=
  if s.history.length ≤ M.massCap then
    keep s bs
  else []
where
  keep (s : State V C) : List (Bundle V C) → List (Event V)
    | [] => s.history
    | q :: qs =>
      let s' := appendBundle M s q
      if s'.history.length ≤ M.massCap then keep s' qs else s.history

private theorem kept_size (M : Model V C) (s : State V C) (hs : s.history.length ≤ M.massCap)
    (bs : List (Bundle V C)) : (candidateHistory.keep M s bs).length ≤ M.massCap := by
  induction bs generalizing s with
  | nil => exact hs
  | cons q qs ih =>
    rw [candidateHistory.keep]
    split
    · rename_i h
      exact ih _ h
    · exact hs

theorem candidate_size (M : Model V C) (s : State V C) (bs : List (Bundle V C)) :
    (candidateHistory M s bs).length ≤ M.massCap := by
  unfold candidateHistory
  split
  · exact kept_size M s ‹_› bs
  · simp

private theorem kept_prefix (M : Model V C) (s : State V C) (bs : List (Bundle V C)) :
    s.history <+: candidateHistory.keep M s bs := by
  induction bs generalizing s with
  | nil => exact List.prefix_rfl
  | cons q qs ih =>
    rw [candidateHistory.keep]
    split
    · exact (List.prefix_append _ _).trans (ih (appendBundle M s q))
    · exact List.prefix_rfl

private theorem extends_keep (M : Model V C) (s : State V C) (B : List (Bundle V C)) :
    (candidateHistory.keep M s B) <+: (B.foldl (appendBundle M) s).history := by
  induction B generalizing s with
  | nil => exact List.prefix_rfl
  | cons q qs ih =>
    rw [candidateHistory.keep,List.foldl_cons]
    split
    · exact ih _
    · exact ((List.prefix_append _ _).trans (kept_prefix M (appendBundle M s q) qs)).trans (ih _)

theorem candidate_in_history (M : Model V C) (s : State V C) (B : List (Bundle V C)) :
    candidateHistory M s B <+: (B.foldl (appendBundle M) s).history := by
  unfold candidateHistory
  split
  · exact extends_keep M s B
  · exact List.nil_prefix

/-- When the original simulation reached one more service, no discarded
    overshooting bundle can contain any mark which completed that service. -/
theorem candidate_contains_prefix (M : Model V C) (s : State V C)
    (pre extra : List (Bundle V C)) (h : (pre.foldl (appendBundle M) s).history.length ≤ M.massCap) :
    (pre.foldl (appendBundle M) s).history <+: candidateHistory M s (pre ++ extra) := by
  have grows (t : State V C) (bs : List (Bundle V C)) :
      t.history.length ≤ (bs.foldl (appendBundle M) t).history.length :=
    ((kept_prefix M t bs).trans (extends_keep M t bs)).length_le
  have hs := (grows s pre).trans h
  rw [candidateHistory,if_pos hs]
  induction pre generalizing s with
  | nil => exact kept_prefix M s extra
  | cons q qs ih =>
    have hnew := (grows (appendBundle M s q) qs).trans h
    simp only [List.cons_append,candidateHistory.keep,if_pos hnew,List.foldl_cons]
    exact ih _ h hnew

omit [LinearOrder V] in
/-- Completing parents in an ordinary component still contribute separately
    because all sums are over vertex labels in the chronological service list. -/
theorem parent_prefix {r : V → ℕ} {b : Edges V} {H P : List (Event V)} {u : V}
    (pre : H <+: P) {e : Event V} (he : e ∈ parents r b H u) :
    e ∈ P ∧ b s(u,e.vertex) = true := by
  have hh := List.mem_of_mem_take he
  obtain ⟨old,hit⟩ := List.mem_filter.mp hh
  exact ⟨pre.sublist.subset old,hit⟩

end GTAll.Service
