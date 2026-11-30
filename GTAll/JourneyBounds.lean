import GTAll.Reservation

namespace GTAll.ClockQueue

open Finset GTAll.Pairing

variable {E V : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]

noncomputable def ringsBy (time : E → ℝ) (p : List (E × E)) (v : ℝ) := (p.filter (fun e => decide (time e.2≤v))).length

/-- All stamps in a stopped trace are later than its start and at most its
    terminal time. Stopping retains exactly the remaining inactive ends. -/
theorem journey_times (owner : E → V) (R : V → ℕ) (seed : Finset V) (time : E → ℝ)
    (pos : ∀ e,0<time e) (distinct : Function.Injective time) {u s b τ t c p}
    (path : Journey owner R seed time u s b τ t c p) (tr : ClockTrace owner R seed time u s b) :
    u≤τ ∧ (∀ e∈p,u<time e.2 ∧ time e.2≤τ) ∧
      ClockTrace owner R seed time τ t c ∧ (∀ e∈t,owner e∉active owner R seed c) := by
  induction path with
  | stop done => exact ⟨le_rfl,by simp,tr,done⟩
  | @ring u s b r w τ t c p hr ha hw first tail ih =>
    have next := ClockTrace.ring tr hr ha hw first
    obtain ⟨hτ,all,fin,stop⟩ := ih next
    have lt := (mark_state owner R seed time pos distinct tr).ahead w (mem_erase.mp hw).2
    refine ⟨lt.le.trans hτ,?_,fin,stop⟩
    intro e he
    rcases List.mem_cons.mp he with rfl|old
    · exact ⟨lt,hτ⟩
    · exact ⟨lt.trans (all e old).1,(all e old).2⟩

theorem journey_queue (owner : E → V) (R : V → ℕ) (seed : Finset V) (time : E → ℝ)
    (pos : ∀ e,0<time e) (distinct : Function.Injective time) {u s b τ t c p}
    (path : Journey owner R seed time u s b τ t c p) (tr : ClockTrace owner R seed time u s b) :
    (∀ v,u≤v → v<τ → 0≤(s.card:ℤ)-1-2*(ringsBy time p v:ℤ)-
      (inactive owner R seed (expiredSet time v):ℤ)) ∧
    (s.card:ℤ)-1-2*(ringsBy time p τ:ℤ)-(inactive owner R seed (expiredSet time τ):ℤ)= -1 := by
  induction path with
  | stop done =>
    refine ⟨fun v he hl => (not_le_of_gt hl he).elim,?_⟩
    simpa [ringsBy] using stopped_queue owner R seed time (mark_state owner R seed time pos distinct tr) done
  | @ring u s b r w τ t c p hr ha hw first tail ih =>
    have next := ClockTrace.ring tr hr ha hw first
    obtain ⟨wait,final⟩ := ih next
    obtain ⟨lt,stamps,_,_⟩ := journey_times owner R seed time pos distinct tail next
    have drop := reserve_count_drop s hr hw
    have succ (v : ℝ) (h : time w≤v) : ringsBy time ((r,w)::p) v=ringsBy time p v+1 := by simp [ringsBy,h]
    refine ⟨?_,by rw [succ _ lt]; push_cast; omega⟩
    intro v hv low
    by_cases h : time w≤v
    · have non := wait v h low
      rw [succ _ h]; push_cast; omega
    · have earlier : v<time w := lt_of_not_ge h
      have empty : p.filter (fun e => decide (time e.2≤v))=[] := by
        apply List.filter_eq_nil_iff.mpr
        intro e he
        simp [not_le_of_gt (earlier.trans (stamps e he).1)]
      have non := waiting_queue owner R seed time (mark_state owner R seed time pos distinct tr) hv hr ha first earlier
      simpa [ringsBy,h,empty] using non

theorem journey_reach (owner : E → V) (R : V → ℕ) (seed : Finset V) (time : E → ℝ) (f : E → E)
    {u s b τ t c p} (path : Journey owner R seed time u s b τ t c p)
    (initialState : Reach owner R seed f s b) (agrees : ∀ e∈p,f e.1=e.2) : Reach owner R seed f t c := by
  induction path with
  | stop _ => exact initialState
  | @ring u s b r w τ t c p hr ha hw first tail ih =>
    have eq : f r=w := agrees (r,w) (by simp)
    apply ih (eq ▸ Reach.expose initialState hr ha)
    exact fun e he => agrees e (List.mem_cons_of_mem _ he)

end GTAll.ClockQueue
