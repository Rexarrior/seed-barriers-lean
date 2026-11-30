import GTAll.ServiceProperties

namespace GTAll.Service

open Finset
variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]

theorem bundles_length (M : Model V C) (T : Finset V) (blocked : Finset C)
    (b : Edges V) (f : ℕ) (s : State V C) : (bundles M T blocked b f s).length ≤ f := by
  induction f generalizing s with
  | zero => simp [bundles]
  | succ f ih =>
    rw [bundles]
    split
    · simp
    · simpa only [List.length_cons] using Nat.succ_le_succ (ih _)

theorem prefix_resume (M : Model V C) (T : Finset V) (blocked : Finset C)
    (b : Edges V) (f : ℕ) (s : State V C) (pre : List (Bundle V C))
    (h : pre <+: bundles M T blocked b f s) :
    bundles M T blocked b f s =
      pre ++ bundles M T blocked b (f-pre.length) (pre.foldl (appendBundle M) s) := by
  induction f generalizing s pre with
  | zero =>
    have he : pre = [] := List.prefix_nil.mp h
    simp [he]
  | succ f ih =>
    cases pre with
    | nil => simp
    | cons a as =>
      cases eq : next M T blocked b s with
      | none => simp [bundles,eq] at h
      | some q =>
        rw [bundles,eq] at h ⊢
        obtain ⟨rfl,rest⟩ := List.cons_prefix_cons.mp h
        simp only [List.length_cons,List.foldl_cons,List.cons_append,Nat.succ_sub_succ_eq_sub]
        exact congrArg (List.cons _) (ih _ _ rest)

theorem prefix_next (M : Model V C) (T : Finset V) (blocked : Finset C) (b : Edges V)
    (f : ℕ) (s : State V C) (pre : List (Bundle V C)) {q : Bundle V C}
    (h : (pre ++ [q]) <+: bundles M T blocked b f s) :
    next M T blocked b (pre.foldl (appendBundle M) s) = some q ∧ pre.length < f := by
  have len := h.length_le.trans (bundles_length M T blocked b f s)
  simp only [List.length_append,List.length_singleton] at len
  have hp : pre <+: bundles M T blocked b f s := (List.prefix_append _ _).trans h
  rw [prefix_resume M T blocked b f s pre hp,List.prefix_append_right_inj] at h
  have nz : f-pre.length ≠ 0 := by omega
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero nz
  rw [hj,bundles] at h
  split at h
  · simp at h
  · rename_i a eq
    exact ⟨(List.cons_prefix_cons.mp h).1 ▸ eq,by omega⟩

theorem prefix_next_extend (M : Model V C) (T : Finset V) (blocked : Finset C) (b : Edges V)
    (f : ℕ) (s : State V C) (pre : List (Bundle V C)) {q : Bundle V C}
    (hp : pre <+: bundles M T blocked b f s) (hf : pre.length < f)
    (h : next M T blocked b (pre.foldl (appendBundle M) s) = some q) :
    (pre ++ [q]) <+: bundles M T blocked b f s := by
  rw [prefix_resume M T blocked b f s pre hp,List.prefix_append_right_inj]
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show f-pre.length ≠ 0 by omega)
  rw [hj,bundles,h]
  exact List.cons_prefix_cons.mpr ⟨rfl,List.nil_prefix⟩

theorem valid_prefix (M : Model V C) (g : Geometry M) (T : Finset V) (blocked : Finset C)
    (b : Edges V) (f : ℕ) (s : State V C) (good : Valid M s) (pre : List (Bundle V C))
    (hp : pre <+: bundles M T blocked b f s) : Valid M (pre.foldl (appendBundle M) s) := by
  induction f generalizing pre s with
  | zero =>
    have he : pre = [] := List.prefix_nil.mp hp
    simpa [he] using good
  | succ f ih =>
    cases pre with
    | nil => exact good
    | cons q qs =>
      cases h : next M T blocked b s with
      | none => simp [bundles,h] at hp
      | some a =>
        obtain ⟨rfl,tail⟩ := List.cons_prefix_cons.mp (by simpa only [bundles,h] using hp)
        exact ih _ (valid_step M g T blocked b _ good h) _ tail

omit [Fintype V] in
theorem history_grows (M : Model V C) (s : State V C) (pre : List (Bundle V C)) :
    s.history <+: (pre.foldl (appendBundle M) s).history := by
  induction pre generalizing s with
  | nil => exact List.prefix_rfl
  | cons q qs ih => exact (List.prefix_append _ _).trans (ih (appendBundle M s q))

omit [Fintype V] in
theorem preceding_source (M : Model V C) (s : State V C) {pre : List (Bundle V C)}
    {q : Bundle V C} (mem : q ∈ pre) : q.source ∈ (pre.foldl (appendBundle M) s).history := by
  induction pre generalizing s with
  | nil => simp at mem
  | cons a as ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · apply (history_grows M (appendBundle M s q) as).sublist.subset
      exact List.mem_append_right _ List.mem_cons_self
    · exact ih _ tail

omit [Fintype V] in
theorem preceding_hit (M : Model V C) (s : State V C) {pre : List (Bundle V C)}
    {q : Bundle V C} (mem : q ∈ pre) {t : C × V} (hit : t ∈ q.hits) :
    t.1 ∈ (pre.foldl (appendBundle M) s).seen := by
  have grows (ss : State V C) (qs : List (Bundle V C)) : ss.seen ⊆ (qs.foldl (appendBundle M) ss).seen := by
    induction qs generalizing ss with
    | nil => rfl
    | cons a as ih => exact (subset_union_left (s₂:=(a.hits.map Prod.fst).toFinset)).trans (ih (appendBundle M ss a))
  induction pre generalizing s with
  | nil => simp at mem
  | cons a as ih =>
    rcases List.mem_cons.mp mem with rfl | h
    · exact grows (appendBundle M s q) as (mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,hit,rfl⟩)))
    · exact ih _ h

end GTAll.Service
