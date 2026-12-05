import GTAll.PhysicalMonotonicity
import GTAll.PhysicalRank

namespace GTAll.Service
open Finset
variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]

omit [Fintype V] in
private theorem label_append (a b : List (Event V)) : labels (a++b)=labels a∪labels b := by
  simp [labels]

/-- No ordinary initialization or component traversal supplies a nonordinary
    source; every such original vertex is served exactly through its own slot. -/
theorem exactly_slow_sources (M : Model V C) (g : Geometry M) (T : Finset V)
    (blocked : Finset C) (b : Edges V) (f : ℕ) (s : State V C) :
    let Q := bundles M T blocked b f s
    M.slow ∩ labels (Q.foldl (appendBundle M) s).history =
      (M.slow∩labels s.history) ∪ labels (Q.map Bundle.source) := by
  induction f generalizing s with
  | zero => simp [bundles,labels]
  | succ f ih =>
    cases chosen : next M T blocked b s with
    | none => simp [bundles,chosen,labels]
    | some q =>
      have slow := (scheduled_properties M T blocked b s chosen).1
      have fresh (v) (hv : v∈labels (expand M.walk q.source.time q.source.score q.hits)) : v∉M.slow := by
        obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
        obtain ⟨a,_,inside⟩ := List.mem_flatMap.mp he
        obtain ⟨v,walked,rfl⟩ := List.mem_map.mp inside
        have comp := (g.walk_mem a.1 a.2 v).mp walked
        intro bad
        rw [g.slow _ bad] at comp
        contradiction
      have one : M.slow∩labels (appendBundle M s q).history=insert q.source.vertex (M.slow∩labels s.history) := by
        change M.slow ∩ labels (s.history ++ q.source :: _) = _
        rw [label_append]
        ext v
        have cons : labels (q.source :: expand M.walk q.source.time q.source.score q.hits) =
            insert q.source.vertex (labels (expand M.walk q.source.time q.source.score q.hits)) := by simp [labels]
        simp only [cons,mem_inter,mem_union,mem_insert]
        constructor
        · rintro ⟨sv,old | eq | fast⟩
          · exact Or.inr ⟨sv,old⟩
          · exact Or.inl eq
          · exact False.elim (fresh v fast sv)
        · rintro (rfl | ⟨sv,old⟩)
          · exact ⟨slow,Or.inr (Or.inl rfl)⟩
          · exact ⟨sv,Or.inl old⟩
      simp only [bundles,chosen,List.foldl_cons,List.map_cons,ih,one]
      simp [labels]

theorem service_counts_distinct (M : Model V C) (g : Geometry M) (T : Finset V) (blocked : Finset C)
    (b : Edges V) (f : ℕ) (s : State V C) (valid : Valid M s) :
    ((bundles M T blocked b f s).map (fun q => q.source.vertex)).Nodup := by
  induction f generalizing s with
  | zero => simp [bundles]
  | succ f ih =>
    cases take : next M T blocked b s with
    | none => simp [bundles,take]
    | some q =>
      simp only [bundles,take,List.map_cons,List.nodup_cons]
      refine ⟨?_,ih _ (valid_step M g T blocked b _ valid take)⟩
      rintro h
      obtain ⟨z,hz,eq⟩ := List.mem_map.mp h
      obtain ⟨pre,tail,step⟩ := List.append_of_mem hz
      have reached : (pre++[z]) <+: bundles M T blocked b f (appendBundle M s q) :=
        ⟨tail,by simp [step]⟩
      have selected := (prefix_next M T blocked b f _ pre reached).1
      have fresh := (scheduled_properties M T blocked b _ selected).2.2.1
      apply fresh
      have preMem := (history_grows M (appendBundle M s q) pre).sublist.subset
        (show q.source∈(appendBundle M s q).history from List.mem_append_right _ List.mem_cons_self)
      exact List.mem_map.mpr ⟨q.source,preMem,eq.symm⟩

omit [Fintype V] in
theorem initial_no_slow (M : Model V C) (g : Geometry M) (order : List (C × V))
    (fixed : ∀ a∈order,M.component a.2=some a.1) (B : Finset C) :
    M.slow∩labels (initial order B).history=∅ := by
  apply eq_empty_iff_forall_not_mem.mpr
  intro v hv
  obtain ⟨slow,inH⟩ := mem_inter.mp hv
  obtain ⟨e,mem,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp inH)
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
  have comp := fixed a (List.mem_filter.mp ha).1
  rw [g.slow _ slow] at comp
  contradiction

theorem capped_source_count (M : Model V C) (g : Geometry M) (order : List (C × V))
    (unique : (order.map Prod.snd).Nodup) (fixed : ∀ a∈order,M.component a.2=some a.1)
    (b : Edges V) :
    let s := initial order ∅
    let qs := bundles M ∅ ∅ b M.serviceCap s
    (upperSources M order b).card=(qs.foldl (appendBundle M) s).services ∧
      M.slow∩labels (qs.foldl (appendBundle M) s).history=upperSources M order b := by
  let s := initial order (∅:Finset C)
  let qs := bundles M ∅ ∅ b M.serviceCap s
  have distinct := service_counts_distinct M g ∅ ∅ b M.serviceCap s (initial_valid M order ∅ unique fixed)
  have uq : ((qs.map Bundle.source).map Event.vertex).Nodup := by simpa [qs,List.map_map,Function.comp_def] using distinct
  constructor
  · change (labels (qs.map Bundle.source)).card=_
    rw [labels,List.toFinset_card_of_nodup uq,List.length_map,List.length_map,final_service_count]
    change qs.length=0+qs.length
    omega
  · simpa [s,qs,upperSources,initial_no_slow M g order fixed ∅] using
      exactly_slow_sources M g ∅ ∅ b M.serviceCap s

end GTAll.Service
