import GTAll.ServiceParents
import GTAll.ServiceExterior
import Mathlib.Data.List.Nodup

namespace GTAll.Service

open Finset
variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]

/-- Information about the actual scheduled service, derived from the simulator. -/
theorem scheduled_properties (M : Model V C) (T : Finset V) (blocked : Finset C)
    (b : Edges V) (s : State V C) {q : Bundle V C} (h : next M T blocked b s = some q) :
    q.source.vertex ∈ M.slow ∧ q.source.vertex ∉ T ∧ q.source.vertex ∉ s.history.map Event.vertex ∧
    s.history.length ≤ M.massCap ∧ s.services < M.serviceCap ∧
    q.source.score = score M.seed M.threshold b s.history q.source.vertex ∧
    q.hits = contacts M.component q.source.vertex b blocked M.scan s.seen ∧
    (q.source.vertex ∉ M.seed → (parents M.threshold b s.history q.source.vertex).length =
      M.threshold q.source.vertex) := by
  unfold next at h
  cases hw : winner M T b s with
  | none => simp [hw] at h
  | some w =>
    simp [hw] at h
    subst q
    unfold winner at hw
    split at hw
    · rename_i perm
      have hfirst : first (calendar M.slow M.seed T M.threshold M.delay b s.history) = some w := by
        cases hf : first (calendar M.slow M.seed T M.threshold M.delay b s.history) with
        | none => simp [hf] at hw
        | some a =>
          by_cases hd : M.deadline.all (fun t => decide ((ofLex a).1 ≤ t)) = true
          · simpa [hf,Option.filter,hd] using hw
          · simp [hf,Option.filter,hd] at hw
      have mem : w ∈ calendar M.slow M.seed T M.threshold M.delay b s.history := by
        unfold first at hfirst
        split at hfirst
        · rename_i hn
          exact Option.some.inj hfirst ▸ min'_mem _ hn
        · contradiction
      obtain ⟨u,_,hprop⟩ := mem_biUnion.mp mem
      unfold proposal at hprop
      split at hprop
      · rename_i eligible
        cases hb : birth M.seed M.threshold b s.history u with
        | none => simp [hb] at hprop
        | some t =>
          simp [hb] at hprop
          subst w
          refine ⟨eligible.1,eligible.2.1,eligible.2.2,perm.1,perm.2,rfl,rfl,?_⟩
          intro ns
          change u ∉ M.seed at ns
          change (parents M.threshold b s.history u).length = M.threshold u
          by_contra no
          simp [birth,ns,no] at hb
      · simp at hprop
    · contradiction

omit [Fintype V] [LinearOrder V] in
theorem unique_contacts (component : V → Option C) (u : V) (b : Edges V)
    (blocked : Finset C) (scan : List V) (seen : Finset C) :
    ((contacts component u b blocked scan seen).map Prod.fst).Nodup := by
  induction scan generalizing seen with
  | nil => simp [contacts]
  | cons v vs ih =>
    cases hv : component v with
    | none => simpa [contacts,hv] using ih seen
    | some c =>
      simp only [contacts,hv]
      split
      · simp only [List.map_cons,List.nodup_cons]
        refine ⟨?_,ih _⟩
        rintro hh
        obtain ⟨⟨z,w⟩,hit,rfl⟩ := List.mem_map.mp hh
        exact (entering_contact component u b blocked vs (insert z seen) hit).2.2.2 (mem_insert_self _ _)
      · exact ih seen

/-- These structural facts hold for any frozen partition and any fixed legal
    component traversal. They only describe labels and component membership. -/
structure Geometry (M : Model V C) : Prop where
  slow : ∀ v ∈ M.slow,M.component v = none
  walk_mem : ∀ c v w,w ∈ M.walk c v ↔ M.component w = some c
  walk_nodup : ∀ c v,(M.walk c v).Nodup

structure Valid (M : Model V C) (s : State V C) : Prop where
  unique : (s.history.map Event.vertex).Nodup
  seen : ∀ e ∈ s.history,∀ c,M.component e.vertex = some c → c ∈ s.seen

omit [Fintype V] [LinearOrder V] [DecidableEq C] in
private theorem expanded_vertices (walk : C → V → List V) (t : ℝ) (a : ℕ) (hits : List (C × V)) :
    (expand walk t a hits).map Event.vertex = hits.flatMap (fun w => walk w.1 w.2) := by
  simp [expand,List.map_flatMap,List.map_map,Function.comp_def]

theorem valid_step (M : Model V C) (g : Geometry M) (T : Finset V) (blocked : Finset C)
    (b : Edges V) (s : State V C) (good : Valid M s) {q : Bundle V C}
    (h : next M T blocked b s = some q) : Valid M (appendBundle M s q) := by
  obtain ⟨slow,_,fresh,_,_,_,hits,_⟩ := scheduled_properties M T blocked b s h
  have uniq : (q.hits.map Prod.fst).Nodup := hits ▸ unique_contacts _ _ _ _ _ _
  have dis (t : C × V) (ht : t ∈ q.hits) : t.1 ∉ s.seen := by
    obtain ⟨c,v⟩ := t
    exact (entering_contact _ _ _ _ _ _ (hits ▸ ht)).2.2.2
  let vs := q.hits.flatMap (fun w => M.walk w.1 w.2)
  have distinct : vs.Nodup := by
    apply List.nodup_flatMap.mpr
    refine ⟨fun w _ => g.walk_nodup _ _,?_⟩
    have pairs : q.hits.Pairwise (fun t y => t.1 ≠ y.1) := by
      simpa only [List.Nodup,List.pairwise_map] using uniq
    exact pairs.imp (fun {t y} ne v ht hy => ne
      (Option.some.inj (((g.walk_mem _ _ _).mp ht).symm.trans ((g.walk_mem _ _ _).mp hy))))
  have inc {v : V} (hvs : v ∈ vs) : ∃ t ∈ q.hits,M.component v = some t.1 := by
    obtain ⟨t,ht,hv⟩ := List.mem_flatMap.mp hvs
    exact ⟨t,ht,(g.walk_mem _ _ _).mp hv⟩
  have mass : (appendBundle M s q).history.map Event.vertex =
      s.history.map Event.vertex ++ q.source.vertex :: vs := by simp [appendBundle,expanded_vertices,vs]
  constructor
  · rw [mass]
    apply good.unique.append
    · apply List.nodup_cons.mpr
      refine ⟨?_,distinct⟩
      intro hvs
      obtain ⟨t,_,bad⟩ := inc hvs
      rw [g.slow _ slow] at bad
      contradiction
    · intro v old new
      rcases List.mem_cons.mp new with eq | hvs
      · exact fresh (eq ▸ old)
      · obtain ⟨t,ht,hv⟩ := inc hvs
        obtain ⟨e,he,rfl⟩ := List.mem_map.mp old
        exact dis t ht (good.seen e he t.1 hv)
  · intro e he c hc
    rcases List.mem_append.mp he with he | he
    · exact mem_union_left _ (good.seen e he c hc)
    · rcases List.mem_cons.mp he with rfl | he
      · rw [g.slow _ slow] at hc
        contradiction
      · have hvs : e.vertex ∈ vs := by
          dsimp only [vs]
          rw [←expanded_vertices M.walk q.source.time q.source.score q.hits]
          exact List.mem_map.mpr ⟨e,he,rfl⟩
        obtain ⟨z,hz,hcomp⟩ := inc hvs
        exact mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr
          ⟨z,hz,Option.some.inj (hcomp.symm.trans hc)⟩))

end GTAll.Service
