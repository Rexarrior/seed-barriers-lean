import GTAll.DeadlinePhysicalCalendar

namespace GTAll.Service
open Finset
open Classical
variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]

noncomputable def selectedBundle (M : Model V C) (blocked : Finset C) (b : Edges V)
    (s : State V C) (v : V) (t : ℝ) : Bundle V C :=
  ⟨⟨v,t,score M.seed M.threshold b s.history v⟩,contacts M.component v b blocked M.scan s.seen⟩

omit [Fintype V] in
/-- Replaying a prescribed winning vertex yields the identical discrete
state for any timestamp/delay assignment, including ordinary completions. -/
theorem selected_ignores_dates (M : Model V C) (d d' : V → ℝ) (blocked : Finset C)
    (b : Edges V) (s s' : State V C) (v : V) (t t' : ℝ)
    (labels : s.history.map Event.vertex=s'.history.map Event.vertex)
    (seen : s.seen=s'.seen) (ranks : s.services=s'.services) :
    let a := appendBundle (withDelay M d) s (selectedBundle (withDelay M d) blocked b s v t)
    let a' := appendBundle (withDelay M d') s' (selectedBundle (withDelay M d') blocked b s' v t')
    a.history.map Event.vertex=a'.history.map Event.vertex ∧ a.seen=a'.seen ∧ a.services=a'.services := by
  simp [appendBundle,withDelay,selectedBundle,expand,List.map_flatMap,List.map_map,Function.comp_def,labels,seen,ranks]

omit [Fintype V] in
/-- A surviving slow label cannot occur in the instantaneous ordinary
part of a bundle. Its prior freshness is therefore preserved. -/
theorem slow_survives_other_bundle (M : Model V C) (g : Geometry M) (s : State V C) (q : Bundle V C)
    (v : V) (slow : v∈M.slow) (fresh : v∉s.history.map Event.vertex) (other : v≠q.source.vertex) :
    v∉(appendBundle M s q).history.map Event.vertex := by
  have off (p : C × V) : v∉M.walk p.1 p.2 := fun h =>
    Option.noConfusion ((g.slow v slow).symm.trans ((g.walk_mem _ _ _).mp h))
  simp [appendBundle,expand,List.map_flatMap,List.map_map,Function.comp_def,fresh,other,off]

/-- A designated live vertex with a strictly earlier residual than its
rivals is the next service in the original scheduler, with its exact
absolute time, original edge contacts and immediate component completions. -/
theorem realized_strict_winner (M : Model V C) (T : Finset V) (blocked : Finset C)
    (b : Edges V) (s : State V C) (t : ℝ) (v : V) (live : v∈waitingSet M T b s)
    (strict : ∀ u∈waitingSet M T b s,u≠v → calendarResidual M b s t v<calendarResidual M b s t u)
    (limits : s.history.length≤M.massCap ∧ s.services<M.serviceCap) (nod : M.deadline=none) :
    next M T blocked b s=some (selectedBundle M blocked b s v (t+calendarResidual M b s t v)) := by
  obtain ⟨slow,permit,fresh,hb⟩ := mem_filter.mp live
  obtain ⟨y,born⟩ := Option.isSome_iff_exists.mp hb
  let due := y+M.delay v
  let slot : Slot V := toLex (due,v)
  let cal := calendar M.slow M.seed T M.threshold M.delay b s.history
  have yes : slot∈cal := (calendar_slot_iff _ _ _ _ _ _ _ _).mpr ⟨slow,permit,fresh,y,born,rfl⟩
  have least (a : Slot V) (mem : a∈cal) : slot≤a := by
    obtain ⟨slow',ok,new,z,birth',time⟩ := (calendar_slot_iff _ _ _ _ _ _ _ _).mp mem
    have wait : (ofLex a).2∈waitingSet M T b s := mem_filter.mpr ⟨slow',ok,new,by simp [birth']⟩
    by_cases eq : (ofLex a).2=v
    · rw [eq,born] at birth'; have same := Option.some.inj birth'
      have id : ofLex slot=ofLex a := Prod.ext (by simpa [slot,due,eq,same] using time.symm) eq.symm
      exact le_of_eq (congrArg toLex id)
    · have gap := strict _ wait eq
      simp only [calendarResidual,born,birth'] at gap
      change toLex (due,v)≤toLex ((ofLex a).1,(ofLex a).2)
      apply Prod.Lex.toLex_le_toLex.mpr; left; change y+M.delay v<(ofLex a).1; rw [time]; exact (sub_lt_sub_iff_right t).mp gap
  have first' : first cal=some slot := by
    unfold first; rw [dif_pos ⟨slot,yes⟩]
    exact congrArg some (le_antisymm (min'_le _ slot yes) (least _ (min'_mem _ _)))
  have win : winner M T b s=some slot := by simp only [winner,if_pos limits]; rw [first']; simp [nod,Option.filter]
  rw [next,win]
  have id : t+calendarResidual M b s t v=due := by simp [calendarResidual,born,due]
  rw [id]; rfl

end GTAll.Service
