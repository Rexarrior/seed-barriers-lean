import GTAll.ServiceSlowTarget

namespace GTAll.Service

open Finset GTAll.Revealment GTAll.Energy
variable {V C : Type*} [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C]

omit [Fintype V] [Fintype C] in
private theorem seen_persists (M : Model V C) (s : State V C) (bs : List (Bundle V C)) :
    s.seen ⊆ (bs.foldl (appendBundle M) s).seen := by
  induction bs generalizing s with
  | nil => exact subset_refl _
  | cons q qs ih =>
    exact (show s.seen ⊆ (appendBundle M s q).seen from subset_union_left).trans (ih _)

omit [Fintype C] in
/-- The exterior source including its physical source score and the actually
    transmitting original undirected edge, for every entered ordinary component. -/
theorem exterior_contact_witness (M : Model V C) (g : Geometry M) (order : List (C × V))
    (uniq : (order.map Prod.snd).Nodup) (fixed : ∀ t ∈ order,M.component t.2=some t.1)
    (T : Deletion V C) (x : Edges V) (q : Bundle V C) (hq : q ∈ simulation M order T x)
    (c : C) (v : V) (hit : (c,v) ∈ q.hits) :
    let D := delFast T c
    let y := exterior (incident (members M c)) x
    q.source.vertex ∈ sources M order D y ∧ v ∈ members M c ∧ x s(q.source.vertex,v)=true ∧
      q.source.score ≤ scoreAt (finalHistory M order D y) q.source.vertex := by
  let s := initial order T.2
  let X := exterior (incident (removed M T)) x
  let D := delFast T c
  let y := exterior (incident (members M c)) x
  obtain ⟨pre,hp⟩ := source_reached M (removed M T) T.2 X s M.serviceCap hq
  have valid := initial_valid M order T.2 uniq fixed
  have choice := (prefix_next M (removed M T) T.2 X M.serviceCap s pre hp).1
  have contact := (scheduled_properties M (removed M T) T.2 X _ choice).2.2.2.2.2.2.1
  have entered := entering_contact _ _ _ _ _ _ (contact ▸ hit)
  have noSeed (t : C × V) (ht : t ∈ order) : t.1 ∉ ({c}:Finset C) := by
    intro hc
    obtain rfl := mem_singleton.mp hc
    apply entered.2.2.2 (seen_persists M s pre _)
    apply List.mem_toFinset.mpr
    apply List.mem_map.mpr
    exact ⟨t,List.mem_filter.mpr ⟨ht,by simpa using entered.2.2.1⟩,rfl⟩
  have ins : insert c T.2 = T.2 ∪ {c} := by ext z; simp [or_comm]
  have init : initial order D.2 = s := by
    change initial order (insert c T.2)=initial order T.2
    rw [ins,initial_delete order T.2 {c} noSeed]
  obtain ⟨q',mem,eq,transmit,comp⟩ := actual_entering_source M g (removed M T) T.2 X s valid
    M.serviceCap pre q hp hit
  have sub : members M c ⊆ removed M D := by rw [removed_fast]; exact subset_union_right
  have run : simulation M order D y =
      bundles M (removed M T ∪ members M c) (T.2 ∪ {c}) (exterior (incident (members M c)) X) M.serviceCap s := by
    rw [simulation_external M order D (members M c) sub x,simulation,init,removed_fast]
    simp only [D,delFast,X,exterior_history_input,ins]
  have hm : q' ∈ simulation M order D y := by rw [run]; exact mem
  dsimp only
  change q.source.vertex ∈ sources M order D y ∧ v ∈ members M c ∧ x s(q.source.vertex,v)=true ∧ _
  refine ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨q'.source,List.mem_map.mpr ⟨q',hm,rfl⟩,congrArg Event.vertex eq⟩),
    mem_filter.mpr ⟨mem_univ _,comp⟩,?_,?_⟩
  · by_cases erased : s(q.source.vertex,v) ∈ incident (removed M T)
    · simp [X,GTAll.Energy.exterior,splice,erased] at transmit
    · simpa [X,GTAll.Energy.exterior,splice,erased] using transmit
  · rw [←eq]
    exact scoreAt_mem (preceding_source M (initial order D.2) hm)

private theorem contact_nonnegative (U C' : Finset V) (a : V → ℕ) (b : Edges V) :
    0 ≤ contactMajorant (fun u v => s(u,v)) U C' (fun w => (a w:ℝ)) b := by
  apply sum_nonneg
  intro u _
  apply sum_nonneg
  intro v _
  apply mul_nonneg (by positivity)
  unfold allPresent
  split <;> norm_num

omit [Fintype C] in
theorem ordinary_target_score (M : Model V C) (g : Geometry M) (order : List (C × V))
    (uniq : (order.map Prod.snd).Nodup) (fixed : ∀ t ∈ order,M.component t.2=some t.1)
    (T : Deletion V C) (x : Edges V) (v : V) (c : C) (hv : M.component v=some c) :
    let D := delFast T c
    let y := exterior (incident (members M c)) x
    (scoreAt (finalHistory M order T x) v:ℝ) ≤ contactMajorant (fun u w => s(u,w))
      (sources M order D y) (members M c) (fun u => (scoreAt (finalHistory M order D y) u:ℝ)) x := by
  let s := initial order T.2
  let H := finalHistory M order T x
  let D := delFast T c
  let y := exterior (incident (members M c)) x
  dsimp only
  have zero := contact_nonnegative (sources M order D y) (members M c) (scoreAt (finalHistory M order D y)) x
  by_cases served : v ∈ labels H
  · obtain ⟨e,he,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp served)
    have id : scoreAt H v=e.score := eq ▸ scoreAt_exact H (final_valid M g order uniq fixed T x) e he
    change (scoreAt H v:ℝ) ≤ _
    rw [id]
    rcases event_origin M s (simulation M order T x) he with start | ⟨q,hq,src | ⟨⟨j,w⟩,ht,walk,a⟩⟩
    · simpa only [initial_zero order T.2 e start,Nat.cast_zero] using zero
    · obtain rfl := src
      obtain ⟨pre,hp⟩ := source_reached M (removed M T) T.2 _ s M.serviceCap hq
      have slow := (scheduled_properties M _ _ _ _ (prefix_next M _ _ _ _ _ pre hp).1).1
      rw [←eq,g.slow _ slow] at hv
      contradiction
    · have comp := (g.walk_mem _ _ _).mp walk
      have same : j=c := Option.some.inj ((by simpa only [eq] using comp : M.component v=some j).symm.trans hv)
      subst j
      obtain ⟨used,root,bit,charged⟩ := exterior_contact_witness M g order uniq fixed T x q hq c w ht
      have major := score_le_contactMajorant (fun u v : V => s(u,v))
        (fun u => (scoreAt (finalHistory M order D y) u:ℝ)) (fun _ _ => Nat.cast_nonneg _)
        used root x bit
      apply le_trans _ major
      rw [a,Nat.cast_add,Nat.cast_one,add_comm]
      exact add_le_add_left (Nat.cast_le.mpr charged) _
  · change (scoreAt H v:ℝ) ≤ _
    rw [scoreAt_zero served,Nat.cast_zero]
    exact zero

end GTAll.Service
