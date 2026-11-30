import GTAll.ServiceWitness

namespace GTAll.Service

open Finset
variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]

omit [Fintype V] in
theorem scoreAt_exact (H : List (Event V)) (uniq : (H.map Event.vertex).Nodup)
    (e : Event V) (he : e ∈ H) : scoreAt H e.vertex = e.score := by
  induction H with
  | nil => simp at he
  | cons a as ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp uniq
    rcases List.mem_cons.mp he with rfl | he
    · have zero := scoreAt_zero (H:=as) (v:=e.vertex) (by simpa [labels] using fresh)
      simp [scoreAt,zero]
    · have ne : a.vertex ≠ e.vertex := fun eq => fresh (eq ▸ List.mem_map.mpr ⟨e,he,rfl⟩)
      simp [scoreAt,ne,ih tail he]

omit [Fintype V] in
theorem event_origin (M : Model V C) (s : State V C) (bs : List (Bundle V C))
    {e : Event V} (he : e ∈ (bs.foldl (appendBundle M) s).history) :
    e ∈ s.history ∨ ∃ q ∈ bs, e=q.source ∨ ∃ t ∈ q.hits,
      e.vertex ∈ M.walk t.1 t.2 ∧ e.score=q.source.score+1 := by
  induction bs generalizing s with
  | nil => exact Or.inl he
  | cons q qs ih =>
    rcases ih (appendBundle M s q) he with here | ⟨a,hs,fromA⟩
    · rcases List.mem_append.mp here with prev | now
      · exact Or.inl prev
      · apply Or.inr
        refine ⟨q,List.mem_cons_self,?_⟩
        rcases List.mem_cons.mp now with src | inside
        · exact Or.inl src
        · obtain ⟨t,ht,h⟩ := List.mem_flatMap.mp inside
          obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
          exact Or.inr ⟨t,ht,hw,rfl⟩
    · exact Or.inr ⟨a,List.mem_cons_of_mem _ hs,fromA⟩

omit [Fintype V] in
theorem initial_valid (M : Model V C) (order : List (C × V)) (blocked : Finset C)
    (unique : (order.map Prod.snd).Nodup)
    (realComponent : ∀ t ∈ order,M.component t.2=some t.1) : Valid M (initial order blocked) := by
  let remain := order.filter (fun t => decide (t.1 ∉ blocked))
  have sub : List.Sublist remain order := List.filter_sublist
  constructor
  · simpa [initial,remain,List.map_map,Function.comp_def] using unique.sublist (sub.map Prod.snd)
  · intro e he c hc
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp he
    have old := sub.subset ht
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,ht,Option.some.inj ((realComponent t old).symm.trans hc)⟩)

omit [Fintype V] [LinearOrder V] in
theorem initial_zero (order : List (C × V)) (blocked : Finset C) :
    ∀ e ∈ (initial order blocked).history,e.score = 0 := by
  intro e he
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp he
  rfl

def slowTotal (M : Model V C) (H : List (Event V)) :=
  ∑ v ∈ M.slow,scoreAt H v

def ordinaryTotal (M : Model V C) (H : List (Event V)) :=
  ∑ v ∈ univ \ M.slow,scoreAt H v

omit [DecidableEq C] in
theorem history_partition (M : Model V C) (H : List (Event V)) :
    (H.map Event.score).sum = ordinaryTotal M H + slowTotal M H := by
  unfold ordinaryTotal slowTotal
  rw [sum_sdiff (subset_univ _),←scoreAt_sum H]
  exact sum_subset (subset_univ _) (fun v _ hv => scoreAt_zero hv)

theorem prefix_total (M : Model V C) (s : State V C) (bs : List (Bundle V C)) :
    ∑ v ∈ labels (candidateHistory M s bs),scoreAt (candidateHistory M s bs) v ≤
      ordinaryTotal M (bs.foldl (appendBundle M) s).history +
        slowTotal M (bs.foldl (appendBundle M) s).history := by
  rw [scoreAt_sum,←history_partition]
  exact scores_monotone (candidate_in_history M s bs)

theorem source_reached (M : Model V C) (T : Finset V) (blocked : Finset C) (b : Edges V)
    (s : State V C) (f : ℕ) {q : Bundle V C} (mem : q ∈ bundles M T blocked b f s) :
    ∃ pre, (pre ++ [q]) <+: bundles M T blocked b f s := by
  obtain ⟨pre,rest,eq⟩ := List.append_of_mem mem
  exact ⟨pre,rest,by simp [eq]⟩

theorem exterior_sources_cost (M : Model V C) (T : Finset V) (blocked : Finset C)
    (b : Edges V) (s : State V C) (f : ℕ) :
    let bs := bundles M T blocked b f s
    let final := (bs.foldl (appendBundle M) s).history
    let U := labels (bs.map Bundle.source)
    U.card ≤ f ∧ (∑ v ∈ U,scoreAt final v) ≤ slowTotal M final := by
  dsimp only
  constructor
  · exact (List.toFinset_card_le _).trans (by simpa [List.length_map] using bundles_length M T blocked b f s)
  · apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.zero_le _)
    intro v hv
    obtain ⟨e,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm
    obtain ⟨pre,hp⟩ := source_reached M T blocked b s f hq
    exact (scheduled_properties M T blocked b _ (prefix_next M T blocked b f s pre hp).1).1

end GTAll.Service
