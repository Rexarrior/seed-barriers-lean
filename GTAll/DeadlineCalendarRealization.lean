import GTAll.DeadlineForcedWinner
import GTAll.DeadlineNominalClock

namespace GTAll.Service
open Finset GTAll.Clocks
open Classical
variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]

/-- Compile a prescribed discrete winner list into tests on the fixed
edge configuration. The guide replay uses zero timestamps everywhere. -/
noncomputable def fitsCalendar (M : Model V C) (b : Edges V) {n h : ℕ} :
    CalendarBranch n h → (Fin n ↪ V) → State V C → Prop
  | .stop _, _, _ => True
  | .step j A tail, e, s =>
    let W := waitingSet M ∅ b s
    e j∈W ∧ (∀ v∈W,∃ i,e i=v) ∧
      A=univ.filter (fun i => e (j.succAbove i)∈W) ∧
      s.history.length≤M.massCap ∧ s.services<M.serviceCap ∧
      fitsCalendar M b tail (j.succAboveEmb.trans e) (appendBundle M s (selectedBundle M ∅ b s (e j) 0))

noncomputable def visitCalendar {n h : ℕ} :
    CalendarBranch n h → (Fin n ↪ V) → (Fin n → ℝ) → ℝ → List (V × ℝ)
  | .stop _, _, _, _ => []
  | .step j A tail,e,x,t => (e j,t+x j) :: visitCalendar tail (j.succAboveEmb.trans e)
      (activeShift A (x j) (fun i => x (j.succAbove i))) (t+x j)

noncomputable def residualVector (M : Model V C) (b : Edges V) (s : State V C) (t : ℝ)
    {n : ℕ} (e : Fin n ↪ V) (i : Fin n) :=
  if e i∈M.slow then calendarResidual M b s t (e i) else M.delay (e i)

/-- On each strict winning branch the original scheduler, including
real edge reads, fresh births and ordinary bundle completions, gives
exactly the branch's labels and its physical cumulative times. Its
arbitrary start state retains the original per-vertex delays. -/
theorem original_calendar_realization (M : Model V C) (g : Geometry M) (b : Edges V)
    (nod : M.deadline=none) {n h : ℕ} (plan : CalendarBranch n h) (e : Fin n ↪ V)
    (start guide : State V C) (t : ℝ) (x : Fin n → ℝ)
    (fixed : fitsCalendar M b plan e guide)
    (labels : start.history.map Event.vertex=guide.history.map Event.vertex)
    (seen : start.seen=guide.seen) (ranks : start.services=guide.services)
    (fresh : ∀ i,e i∈M.slow → e i∉start.history.map Event.vertex)
    (res : x=residualVector M b start t e) (occurs : x∈plan.occurs) :
    (bundles M ∅ ∅ b h start).map (fun q => (q.source.vertex,q.source.time))=
      visitCalendar plan e x t := by
  induction plan generalizing t start guide with
  | stop => rfl
  | @step n h j A tail ih =>
    obtain ⟨eligible,cover,rivals,cap,svc,valid⟩ := fixed
    have liveEq := waiting_ignores_dates M M ∅ b start guide rfl rfl rfl labels
    let v := e j
    have wait : v∈waitingSet M ∅ b start := liveEq ▸ eligible
    have sl : v∈M.slow := (mem_filter.mp wait).1
    have gap : calendarResidual M b start t v=x j := by rw [res]; simp [residualVector,v,sl]
    have race : (∀ i∈A,x j<x (j.succAbove i)) ∧
        activeShift A (x j) (fun i => x (j.succAbove i))∈tail.occurs := occurs.2
    have minimum (u) (hu : u∈waitingSet M ∅ b start) (ne : u≠v) :
        calendarResidual M b start t v<calendarResidual M b start t u := by
      have hu' := liveEq ▸ hu
      obtain ⟨i,rfl⟩ := cover u hu'
      have inj : i≠j := fun eq => ne (congrArg e eq)
      obtain ⟨k,id⟩ := Fin.exists_succAbove_eq inj
      have mem : k∈A := rivals ▸ mem_filter.mpr ⟨mem_univ _,by simpa only [id] using hu'⟩
      have small := race.1 k mem
      rw [id] at small
      have si := (mem_filter.mp hu).1
      rw [gap,show calendarResidual M b start t (e i)=x i from by rw [res]; simp [residualVector,si]]
      exact small
    have lengths := congrArg List.length labels
    simp only [List.length_map] at lengths
    let q := selectedBundle M ∅ b start v (t+x j)
    let q₀ := selectedBundle M ∅ b guide v 0
    have chosen : next M ∅ ∅ b start=some q := by
      simpa only [q,gap] using realized_strict_winner M ∅ ∅ b start t v wait minimum ⟨lengths.trans_le cap,ranks.trans_lt svc⟩ nod
    let e' := j.succAboveEmb.trans e
    let next := appendBundle M start q
    let zero := appendBundle M guide q₀
    have states : next.history.map Event.vertex=zero.history.map Event.vertex ∧ next.seen=zero.seen ∧ next.services=zero.services :=
      selected_ignores_dates M M.delay M.delay ∅ b start guide v (t+x j) 0 labels seen ranks
    have ne (i : Fin n) : e' i≠q.source.vertex := fun eq => Fin.succAbove_ne j i (e.injective eq)
    have alive (i : Fin n) (hs : e' i∈M.slow) : e' i∉next.history.map Event.vertex :=
      slow_survives_other_bundle M g start q _ hs (fresh _ hs) (ne i)
    have xs : activeShift A (x j) (fun i => x (j.succAbove i))=residualVector M b next (t+x j) e' := by
      funext i
      have mem : i∈A ↔ e' i∈waitingSet M ∅ b start := by rw [rivals,liveEq]; simp [e']
      by_cases slow : e' i∈M.slow
      · have upd := physical_residual_update M ∅ b start q t (e' i) slow (by simp) (fresh _ slow)
        change calendarResidual M b next (t+x j) (e' i)=_ at upd
        have old : x (j.succAbove i)=calendarResidual M b start t (e' i) := by
          rw [res]; change (if e' i∈M.slow then calendarResidual M b start t (e' i) else M.delay (e' i))=_; rw [if_pos slow]
        change _=(if e' i∈M.slow then _ else _); rw [if_pos slow,upd]
        have duration : q.source.time-t=x j := by change t+x j-t=x j; ring
        rw [duration]
        by_cases active : i∈A
        · simp only [activeShift,active,mem.mp active,if_true,old]
        · have off : e' i∉waitingSet M ∅ b start := fun h => active (mem.mpr h)
          simp only [activeShift,active,off,if_false,old]
      · have off : i∉A := fun hi => slow (mem_filter.mp (mem.mp hi)).1
        have old : x (j.succAbove i)=M.delay (e' i) := by
          rw [res]; change (if e' i∈M.slow then calendarResidual M b start t (e' i) else M.delay (e' i))=_; rw [if_neg slow]
        simp [activeShift,off,residualVector,slow,old]
    rw [bundles,chosen]
    simp only [List.map_cons,visitCalendar]
    exact congrArg (List.cons (v,t+x j)) (ih e' next zero (t+x j) _ valid states.1 states.2.1 states.2.2 alive xs race.2)

end GTAll.Service
