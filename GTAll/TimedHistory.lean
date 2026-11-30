import GTAll.TimedParents
import GTAll.WitnessCharging

namespace GTAll.Service
open Finset
variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]

theorem source_time_nonneg (M : Model V C) (T : Finset V) (blocked : Finset C)
    (b : Edges V) (s : State V C) (delay : ∀ u∈M.slow,0≤M.delay u)
    (old : ∀ e∈s.history,0≤e.time) {q : Bundle V C} (take : next M T blocked b s=some q) :
    0≤q.source.time := by
  have prop := scheduled_properties M T blocked b s take
  have mem := (scheduled_le_all M T blocked b s take).1
  obtain ⟨_,_,_,z,born,time⟩ := (calendar_slot_iff _ _ _ _ _ _ _ _).mp mem
  change birth M.seed M.threshold b s.history q.source.vertex=some z at born
  change q.source.time=z+M.delay q.source.vertex at time
  have zero : 0≤z := by
    unfold birth at born
    split at born
    · simpa using (Option.some.inj born).le
    · dsimp only at born
      split at born
      · obtain ⟨a,ha,eq⟩ := Option.map_eq_some'.mp born
        obtain ⟨pre,last⟩ := List.getLast?_eq_some_iff.mp ha
        have inH := parent_prefix (H:=s.history) (P:=s.history) List.prefix_rfl
          (show a∈parents M.threshold b s.history q.source.vertex from by simp [last])
        exact (old a inH.1).trans_eq eq
      · contradiction
  rw [time]
  exact add_nonneg zero (delay _ prop.1)

theorem timed_bundle (M : Model V C) (g : Geometry M) (order : List (C × V))
    (unique : (order.map Prod.snd).Nodup) (fixed : ∀ a∈order,M.component a.2=some a.1)
    (complete : ∀ a∈order,∀ v,M.component v=some a.1 → (a.1,v)∈order)
    (delay : ∀ u∈M.slow,0≤M.delay u) (positive : ∀ u∈M.slow,0<M.threshold u)
    (T : Finset V) (blocked : Finset C) (b : Edges V) (s : State V C) (uniq : (s.history.map Event.vertex).Nodup)
    (chron : s.history.Pairwise (fun a b => a.time≤b.time)) (nn : ∀ e∈s.history,0≤e.time)
    (old : ∀ e∈s.history,Timed M order b e) {q : Bundle V C} (take : next M T blocked b s=some q) :
    ∀ e∈(appendBundle M s q).history,Timed M order b e := by
  have src := timed_scheduled_source M g order unique fixed delay positive T blocked b s uniq chron nn old take
  have props := scheduled_properties M T blocked b s take
  intro e he
  rcases List.mem_append.mp he with prev | now
  · exact old e prev
  rcases List.mem_cons.mp now with rfl | added
  · exact src
  obtain ⟨⟨c,w⟩,hit,root⟩ := List.mem_flatMap.mp added
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp root
  have req := props.2.2.2.2.2.2.1 ▸ hit
  have edge := entering_contact _ _ _ _ _ _ req
  obtain ⟨W,on,paid,realize⟩ := src
  have scanned : w∈M.scan := by
    have scan_mem (scan : List V) (seen : Finset C) (h : (c,w)∈contacts M.component q.source.vertex b blocked scan seen) :
        w∈scan := by
      induction scan generalizing seen with
      | nil => simp [contacts] at h
      | cons u us ih =>
        cases hc : M.component u with
        | none => exact List.mem_cons_of_mem _ (ih _ (by simpa [contacts,hc] using h))
        | some d =>
          simp only [contacts,hc] at h
          split at h
          · rcases List.mem_cons.mp h with eq | tail
            · exact List.mem_cons.mpr (Or.inl (Prod.mk.inj eq).2)
            · exact List.mem_cons_of_mem _ (ih _ tail)
          · exact List.mem_cons_of_mem _ (ih _ h)
    exact scan_mem _ _ req
  refine ⟨insert s(q.source.vertex,w) W,?_,(card_insert_le _ _).trans (Nat.add_le_add_right paid _),?_⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl | prev
    · exact edge.2.1
    · exact on i prev
  · intro y active
    exact component_due M g order fixed complete y _ _ w v c props.1
      (realize y (fun i hi => active i (mem_insert_of_mem hi))) scanned (active _ (mem_insert_self _ _))
      edge.1 ((g.walk_mem _ _ _).mp hv)

/-- Every original event in an actual capped trace has a physical timed witness
    paid by the score. Its guarantee holds against any replacement edge vector. -/
theorem every_timed_witness (M : Model V C) (g : Geometry M) (order : List (C × V))
    (unique : (order.map Prod.snd).Nodup) (fixed : ∀ a∈order,M.component a.2=some a.1)
    (complete : ∀ a∈order,∀ v,M.component v=some a.1 → (a.1,v)∈order)
    (delay : ∀ u∈M.slow,0≤M.delay u) (positive : ∀ u∈M.slow,0<M.threshold u)
    (T : Finset V) (blocked : Finset C) (b : Edges V) (f : ℕ) :
    let s := initial order blocked
    ∀ e∈((bundles M T blocked b f s).foldl (appendBundle M) s).history,Timed M order b e := by
  have go (f : ℕ) (s : State V C) (good : Valid M s)
      (chron : (((bundles M T blocked b f s).foldl (appendBundle M) s).history).Pairwise
        (fun a b => a.time≤b.time)) (nn : ∀ e∈s.history,0≤e.time) (old : ∀ e∈s.history,Timed M order b e) :
      ∀ e∈((bundles M T blocked b f s).foldl (appendBundle M) s).history,Timed M order b e := by
    induction f generalizing s with
    | zero => exact old
    | succ f ih =>
      cases chosen : next M T blocked b s with
      | none => simpa [bundles,chosen] using old
      | some q =>
        have sorted := chron.sublist (history_grows M s (bundles M T blocked b (f+1) s)).sublist
        simp only [bundles,chosen,List.foldl_cons] at chron ⊢
        apply ih _ (valid_step M g T blocked b s good chosen) chron _
          (timed_bundle M g order unique fixed complete delay positive T blocked b s good.unique sorted nn old chosen)
        intro e he
        rcases List.mem_append.mp he with prev | now
        · exact nn _ prev
        · rw [one_bundle_time M q e now]
          exact source_time_nonneg M T blocked b s delay nn chosen
  apply go f _ (initial_valid M order blocked unique fixed) (ordered_from_initial M order blocked T b f delay)
  · intro e he
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp he
    exact le_rfl
  · intro e he
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    exact ⟨∅,by simp,by simp,fun y _ => timeZero_served M order y _ (List.mem_filter.mp ha).1⟩

end GTAll.Service
