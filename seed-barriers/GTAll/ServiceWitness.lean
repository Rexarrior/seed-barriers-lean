import GTAll.ServiceSplit
import GTAll.ServiceLedger

namespace GTAll.Service

open Finset
variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]

/-- When an actual target serves, its completing parents (including their
    original scores) are in the capped, additionally deleted physical history. -/
theorem actual_parent_witness (M : Model V C) (g : Geometry M) (T : Finset V)
    (blocked : Finset C) (b : Edges V) (s : State V C) (valid : Valid M s) (f : ℕ)
    (pre : List (Bundle V C)) (q : Bundle V C)
    (reached : (pre ++ [q]) <+: bundles M T blocked b f s)
    (k : ℕ) (r : M.threshold q.source.vertex = k+1) (ns : q.source.vertex ∉ M.seed) :
    let u := q.source.vertex
    let ext := bundles M (T ∪ {u}) blocked (GTAll.Energy.exterior (incident {u}) b) f s
    let P := candidateHistory M s ext
    (q.source.score:ℝ) ≤ GTAll.Energy.parentMajorant (GTAll.Energy.edgeAt u)
      (labels P) k (fun v => (scoreAt P v:ℝ)) b := by
  let u := q.source.vertex
  let cur := pre.foldl (appendBundle M) s
  have hp : pre <+: bundles M T blocked b f s := (List.prefix_append _ _).trans reached
  obtain ⟨nxt,_⟩ := prefix_next M T blocked b f s pre reached
  obtain ⟨slow,_,fresh,bcap,_,actual,_,size⟩ := scheduled_properties M T blocked b cur nxt
  have outside (e : Event V) (he : e ∈ cur.history) : e.vertex ∉ ({u}:Finset V) := by
    intro eq
    exact fresh (List.mem_map.mpr ⟨e,he,mem_singleton.mp eq⟩)
  have whole (v : V) (c : C) (hs : M.component v=some c) :
      (v∈({u}:Finset V) ↔ c∈(∅:Finset C)) := by
    simp only [mem_singleton,not_mem_empty,iff_false]
    intro eq
    subst v
    rw [g.slow u slow] at hs
    contradiction
  have replay := prefix_delete M {u} T ∅ blocked whole (fun c v w h => (g.walk_mem c v w).mp h)
    b f s (fun e he => outside e ((history_grows M s pre).sublist.subset he)) pre hp
    (fun a ha => ⟨outside _ (preceding_source M s ha),fun t _ => not_mem_empty _⟩)
  simp only [union_empty] at replay
  obtain ⟨extra,earlierEq⟩ := replay
  dsimp only
  rw [←earlierEq,actual]
  exact parent_monomial_bound M.seed M.threshold b _ _ u k ns r (size ns)
    (valid_prefix M g T blocked b f s valid pre hp).unique
    (candidate_contains_prefix M s pre extra bcap)

/-- The first service reaching a surviving ordinary component also occurs in
    the component-deleted exterior, even when its contacts produce an overshoot. -/
theorem actual_entering_source (M : Model V C) (g : Geometry M) (T : Finset V)
    (blocked : Finset C) (b : Edges V) (s : State V C) (valid : Valid M s) (f : ℕ)
    (pre : List (Bundle V C)) (q : Bundle V C) {t : C × V}
    (reached : (pre ++ [q]) <+: bundles M T blocked b f s) (entered : t ∈ q.hits) :
    let D := univ.filter (fun v => M.component v=some t.1)
    let ext := bundles M (T ∪ D) (blocked ∪ {t.1}) (GTAll.Energy.exterior (incident D) b) f s
    ∃ q' ∈ ext,q'.source = q.source ∧ b s(q.source.vertex,t.2) = true ∧ M.component t.2 = some t.1 := by
  let D := univ.filter (fun v => M.component v=some t.1)
  let cur := pre.foldl (appendBundle M) s
  have hp : pre <+: bundles M T blocked b f s := (List.prefix_append _ _).trans reached
  obtain ⟨nxt,fuel⟩ := prefix_next M T blocked b f s pre reached
  obtain ⟨slow,_,_,_,_,_,hits,_⟩ := scheduled_properties M T blocked b cur nxt
  have step (a : Bundle V C) (ha : a ∈ pre) : ∃ s',next M T blocked b s' = some a := by
    obtain ⟨earlier,later,eq⟩ := List.append_of_mem ha
    have earlierEq : (earlier ++ [a]) <+: bundles M T blocked b f s := by
      apply List.IsPrefix.trans _ hp
      rw [eq]
      exact ⟨later,by simp⟩
    exact ⟨_,(prefix_next M T blocked b f s earlier earlierEq).1⟩
  have whole (v : V) (c : C) (hc : M.component v=some c) :
      (v∈D ↔ c∈({t.1}:Finset C)) := by simp [D,hc]
  have sourceOut {a : Bundle V C} (hs : a.source.vertex ∈ M.slow) : a.source.vertex ∉ D := by
    simp [D,g.slow _ hs]
  obtain ⟨c,v⟩ := t
  have hi := entering_contact _ _ _ _ _ _ (hits ▸ entered)
  have safe (a : Bundle V C) (am : a ∈ pre) :
      a.source.vertex ∉ D ∧ ∀ z ∈ a.hits,z.1 ∉ ({c}:Finset C) := by
    obtain ⟨s',eq⟩ := step a am
    refine ⟨sourceOut (scheduled_properties M T blocked b s' eq).1,?_⟩
    intro z hz mem
    exact hi.2.2.2 (mem_singleton.mp mem ▸ preceding_hit M s am hz)
  have good := valid_prefix M g T blocked b f s valid pre hp
  have clean (e : Event V) (he : e ∈ cur.history) : e.vertex ∉ D := fun hd =>
    hi.2.2.2 (good.seen e he c ((mem_filter.mp hd).2))
  have init (e) (he : e∈s.history) := clean e ((history_grows M s pre).sublist.subset he)
  have replay := prefix_delete M D T {c} blocked whole (fun j x y h => (g.walk_mem _ _ _).mp h)
    b f s init pre hp safe
  obtain ⟨q',new,eq⟩ := source_delete M D T {c} blocked b cur clean nxt (sourceOut slow)
  have ext := prefix_next_extend M (T ∪ D) (blocked ∪ {c}) _ f s pre replay fuel new
  exact ⟨q',ext.sublist.subset (by simp),eq,hi.2.1,hi.1⟩

end GTAll.Service
