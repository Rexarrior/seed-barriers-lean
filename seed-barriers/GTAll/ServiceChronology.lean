import GTAll.ServiceBirthTime

namespace GTAll.Service

open Finset
variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]

/-- All new slots following an actual service are either retained from the old
    calendar or born at its exact time. Nonnegative delays therefore make the
    next service chronological even across instantaneous component traversals. -/
theorem next_calendar_after_service (M : Model V C) (T : Finset V) (blocked : Finset C)
    (b : Edges V) (s : State V C) (delay : ∀ u∈M.slow,0≤M.delay u)
    {q : Bundle V C} (chosen : next M T blocked b s=some q) :
    ∀ w∈calendar M.slow M.seed T M.threshold M.delay b (appendBundle M s q).history,
      q.source.time≤(ofLex w).1 := by
  intro w hw
  obtain ⟨slow,alive,new,birthday,born,time⟩ := (calendar_slot_iff _ _ _ _ _ _ _ _).mp hw
  let u := (ofLex w).2
  have fresh : u∉s.history.map Event.vertex := fun h => new (by
    simpa only [appendBundle,List.map_append,List.mem_append] using
      Or.inl (b:=u ∈ (q.source :: expand M.walk q.source.time q.source.score q.hits).map Event.vertex) h)
  cases prev : birth M.seed M.threshold b s.history u with
  | none =>
    have now := newly_born_at_bundle M.seed M.threshold b s.history _ u _ _ (one_bundle_time M q) prev born
    rw [time,now]
    exact le_add_of_nonneg_right (delay _ slow)
  | some t =>
    have same := persist_birth M.seed M.threshold b s.history (q.source :: expand M.walk q.source.time q.source.score q.hits) u prev
    have eq : birthday=t := Option.some.inj (born.symm.trans same)
    exact (scheduled_le_all M T blocked b s chosen).2 w ((calendar_slot_iff _ _ _ _ _ _ _ _).mpr
      ⟨slow,alive,fresh,t,prev,by simpa [eq] using time⟩)

/-- Chronology for the entire physical history assuming a legal initial
    history and no initially scheduled slot earlier than its last event. -/
theorem history_chronological (M : Model V C) (T : Finset V) (blocked : Finset C)
    (b : Edges V) (f : ℕ) (s : State V C) (delay : ∀ u∈M.slow,0≤M.delay u)
    (prev : s.history.Pairwise (fun a b => a.time≤b.time))
    (boundary : ∀ e∈s.history,∀ w∈calendar M.slow M.seed T M.threshold M.delay b s.history,
      e.time≤(ofLex w).1) :
    (((bundles M T blocked b f s).foldl (appendBundle M) s).history).Pairwise (fun a b => a.time≤b.time) := by
  induction f generalizing s with
  | zero => exact prev
  | succ f ih =>
    rw [bundles]
    split
    · exact prev
    · rename_i q chosen
      let Δ := q.source :: expand M.walk q.source.time q.source.score q.hits
      have step := scheduled_le_all M T blocked b s chosen
      have old (e) (he : e∈s.history) : e.time≤q.source.time := boundary e he _ step.1
      have common (e) (he : e∈Δ) : e.time=q.source.time := one_bundle_time M q _ he
      have Δsorted : Δ.Pairwise (fun a b => a.time≤b.time) :=
        List.pairwise_of_forall_mem_list (fun a ha b hb => (common a ha).trans_le (common b hb).symm.le)
      apply ih
      · exact List.pairwise_append.mpr ⟨prev,Δsorted,fun e he a ha => (old e he).trans_eq (common a ha).symm⟩
      · intro e he w hw
        apply le_trans _ (next_calendar_after_service M T blocked b s delay chosen w hw)
        rcases List.mem_append.mp he with he | he
        · exact old e he
        · exact (common e he).le

end GTAll.Service
