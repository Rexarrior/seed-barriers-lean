import GTAll.DeadlineOriginalLaw
import GTAll.DeadlineActiveRace

namespace GTAll.Service
open Finset
open Classical
variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]

noncomputable def waitingSet (M : Model V C) (T : Finset V) (b : Edges V) (s : State V C) :=
  M.slow.filter (fun v => v∉T ∧ v∉s.history.map Event.vertex ∧ (birth M.seed M.threshold b s.history v).isSome)

noncomputable def calendarResidual (M : Model V C) (b : Edges V) (s : State V C) (t : ℝ) (v : V) :=
  match birth M.seed M.threshold b s.history v with
  | none => M.delay v
  | some birthday => birthday+M.delay v-t

omit [Fintype V] [LinearOrder V] in
private theorem parent_vertex_list (r : V → ℕ) (b : Edges V) (H : List (Event V)) (v : V) :
    (parents r b H v).map Event.vertex=((H.map Event.vertex).filter (fun x => b s(v,x))).take (r v) := by
  simp [parents,List.map_take,List.filter_map,Function.comp_def]

omit [Fintype V] [DecidableEq C] in
/-- The set entering the race depends only on the fixed seed/environment,
the actual edge bits and the sequence of already served vertex labels.
A conditioning on that set never needs the numerical service times. -/
theorem waiting_ignores_dates (M M' : Model V C) (T : Finset V) (b : Edges V) (s s' : State V C)
    (slow : M.slow=M'.slow) (seed : M.seed=M'.seed) (thr : M.threshold=M'.threshold)
    (labels : s.history.map Event.vertex=s'.history.map Event.vertex) :
    waitingSet M T b s=waitingSet M' T b s' := by
  have parents' (v : V) : (parents M.threshold b s.history v).length=(parents M'.threshold b s'.history v).length := by
    have eq : (parents M.threshold b s.history v).map Event.vertex=(parents M'.threshold b s'.history v).map Event.vertex := by
      rw [parent_vertex_list,parent_vertex_list,labels,thr]
    simpa only [List.length_map] using congrArg List.length eq
  ext v
  simp only [waitingSet,mem_filter,slow,labels,birth,seed,thr]
  by_cases mem : v∈M'.seed
  · simp [mem]
  · have len := parents' v
    rw [thr] at len
    simp only [mem,if_false,len]
    by_cases eq : (parents M'.threshold b s'.history v).length=M'.threshold v
    · have empty : parents M'.threshold b s.history v=[] ↔ parents M'.threshold b s'.history v=[] := by
        rw [←List.length_eq_zero_iff,←List.length_eq_zero_iff,len]
      simp [eq,empty]
    · simp [eq]

omit [Fintype V] in
/-- Every physical bundle advances the remaining clocks by its elapsed
gap on precisely the old active labels. Newly born and still dormant
survivors retain their original durations. -/
theorem physical_residual_update (M : Model V C) (T : Finset V) (b : Edges V)
    (s : State V C) (q : Bundle V C) (t : ℝ) (v : V) (slow : v∈M.slow)
    (allowed : v∉T) (fresh : v∉s.history.map Event.vertex) :
    calendarResidual M b (appendBundle M s q) q.source.time v=
      GTAll.Clocks.activeShift (waitingSet M T b s) (q.source.time-t) (calendarResidual M b s t) v := by
  let Δ := q.source :: expand M.walk q.source.time q.source.score q.hits
  have common (e) (h : e∈Δ) := one_bundle_time M q e h
  change (match birth M.seed M.threshold b (s.history++Δ) v with
    | none => M.delay v | some y => y+M.delay v-q.source.time)=_
  cases old : birth M.seed M.threshold b s.history v with
  | some y =>
    have later := persist_birth M.seed M.threshold b s.history Δ v old
    have active : v∈waitingSet M T b s := mem_filter.mpr ⟨slow,allowed,fresh,by simp [old]⟩
    simp only [later,GTAll.Clocks.activeShift,active,if_true,calendarResidual,old]; ring
  | none =>
    cases later : birth M.seed M.threshold b (s.history++Δ) v with
    | none => simp [GTAll.Clocks.activeShift,waitingSet,slow,allowed,fresh,old,calendarResidual]
    | some y =>
      have id := newly_born_at_bundle M.seed M.threshold b s.history Δ v q.source.time y common old later
      simp [GTAll.Clocks.activeShift,waitingSet,slow,allowed,fresh,old,calendarResidual,id]

/-- The chosen physical outside service consumes the minimum residual of
its actual active set. Bundled ordinary completions cost no further time. -/
theorem physical_minimum_gap (M : Model V C) (T : Finset V) (blocked : Finset C)
    (b : Edges V) (s : State V C) (q : Bundle V C) (t : ℝ) (chosen : next M T blocked b s=some q) :
    q.source.vertex∈waitingSet M T b s ∧
    calendarResidual M b s t q.source.vertex=q.source.time-t ∧
    ∀ v∈waitingSet M T b s,q.source.time-t≤calendarResidual M b s t v := by
  have step := scheduled_le_all M T blocked b s chosen
  obtain ⟨slow,permit,fresh,y,born,due⟩ := (calendar_slot_iff _ _ _ _ _ _ _ _).mp step.1
  change q.source.time=y+M.delay q.source.vertex at due
  change birth M.seed M.threshold b s.history q.source.vertex=some y at born
  refine ⟨mem_filter.mpr ⟨slow,permit,fresh,by simp [born]⟩,by simp [calendarResidual,born,due],?_⟩
  intro v mem
  obtain ⟨slow,permit,fresh,isSome⟩ := mem_filter.mp mem
  obtain ⟨y,born⟩ := Option.isSome_iff_exists.mp isSome
  have inCal := (calendar_slot_iff M.slow M.seed T M.threshold M.delay b s.history (toLex (y+M.delay v,v))).mpr
    ⟨slow,permit,fresh,y,born,rfl⟩
  exact (sub_le_sub_right (step.2 _ inCal) t).trans_eq (by simp [calendarResidual,born])

end GTAll.Service
