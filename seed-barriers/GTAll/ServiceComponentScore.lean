import GTAll.OriginalEnergyContraction

namespace GTAll.Service

open Finset
variable {V C : Type*} [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C]

omit [Fintype V] [Fintype C] in
private theorem expansion_record (M : Model V C) (s : State V C) (bs : List (Bundle V C))
    {q : Bundle V C} (hq : q ∈ bs) {t : C × V} (hit : t ∈ q.hits)
    {w : V} (hw : w ∈ M.walk t.1 t.2) :
    (⟨w,q.source.time,q.source.score+1⟩ : Event V) ∈ (bs.foldl (appendBundle M) s).history := by
  induction bs generalizing s with
  | nil => simp at hq
  | cons a as ih =>
    rcases List.mem_cons.mp hq with rfl | tail
    · apply (history_grows M (appendBundle M s q) as).sublist.subset
      apply List.mem_append_right
      apply List.mem_cons_of_mem
      exact List.mem_flatMap.mpr ⟨t,hit,List.mem_map.mpr ⟨w,hw,rfl⟩⟩
    · exact ih _ tail

omit [Fintype C] in
theorem equal_component_scores (M : Model V C) (g : Geometry M) (order : List (C × V))
    (uniq : (order.map Prod.snd).Nodup) (fixed : ∀ t ∈ order,M.component t.2=some t.1)
    (T : Deletion V C) (x : Edges V) (c : C) {v w : V} (hv : M.component v=some c)
    (hw : M.component w=some c) :
    scoreAt (finalHistory M order T x) v = scoreAt (finalHistory M order T x) w := by
  let s := initial order T.2
  let B := simulation M order T x
  let H := finalHistory M order T x
  have distinct := final_valid M g order uniq fixed T x
  have oneSide (v w : V) (hv : M.component v=some c) (hw : M.component w=some c) :
      scoreAt H v ≤ scoreAt H w := by
    by_cases served : v ∈ labels H
    · obtain ⟨e,he,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp served)
      have orig : scoreAt H v=e.score := eq ▸ scoreAt_exact H distinct e he
      rw [orig]
      rcases event_origin M s B he with init | ⟨q,hq,src | ⟨t,hit,win,charge⟩⟩
      · rw [initial_zero _ _ _ init]
        exact Nat.zero_le _
      · subst e
        obtain ⟨pre,hp⟩ := source_reached M (removed M T) T.2 _ s M.serviceCap hq
        have slow := (scheduled_properties M _ _ _ _ (prefix_next M _ _ _ _ _ pre hp).1).1
        rw [←eq,g.slow _ slow] at hv
        contradiction
      · have comp := (g.walk_mem _ _ _).mp win
        have same : t.1=c := Option.some.inj ((by simpa only [eq] using comp : M.component v=some t.1).symm.trans hv)
        have inside : w ∈ M.walk t.1 t.2 := (g.walk_mem _ _ _).mpr (by simpa only [same] using hw)
        rw [charge]
        exact scoreAt_mem (expansion_record M s B hq hit inside)
    · rw [scoreAt_zero served]
      exact Nat.zero_le _
  exact le_antisymm (oneSide v w hv hw) (oneSide w v hw hv)

noncomputable def componentScore (M : Model V C) (H : List (Event V)) (c : C) :=
  if h : (members M c).Nonempty then scoreAt H h.choose else 0

/-- The ordinary score statistic used in the integral is exactly the
    manuscript's size-weighted sum of component scores, including unentered
    and seeded components with their zero score. -/
theorem weighted_component_statistic (M : Model V C) (g : Geometry M)
    (partition : ∀ v,M.component v=none ↔ v∈M.slow)
    (order : List (C × V)) (uniq : (order.map Prod.snd).Nodup)
    (fixed : ∀ t ∈ order,M.component t.2=some t.1)
    (T : Deletion V C) (x : Edges V) :
    F M order T x = ∑ c : C,((members M c).card : ℝ) * componentScore M (finalHistory M order T x) c := by
  let H := finalHistory M order T x
  have partitionSum := component_partition M partition (fun v => (scoreAt H v:ℝ))
  change (↑(∑ v ∈ univ \ M.slow,scoreAt H v):ℝ) = _
  rw [Nat.cast_sum,←partitionSum]
  apply sum_congr rfl
  intro c _
  calc
    _ = ∑ _ ∈ members M c,(componentScore M H c:ℝ) := by
      apply sum_congr rfl
      intro v hv
      have h : (members M c).Nonempty := ⟨v,hv⟩
      rw [componentScore,dif_pos h]
      exact_mod_cast equal_component_scores M g order uniq fixed T x c (mem_filter.mp hv).2 (mem_filter.mp h.choose_spec).2
    _ = _ := by simp [H]

end GTAll.Service
