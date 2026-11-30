import GTAll.ClockBootstrap

namespace GTAll.ClockQueue

open Finset GTAll.Clocks MeasureTheory

variable {E V : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]

theorem strictly_ordered_rings (owner : E → V) (R : V → ℕ) (seed : Finset V) (time : E → ℝ)
    (pos : ∀ e,0<time e) (distinct : Function.Injective time) {u s b τ t c p}
    (path : Journey owner R seed time u s b τ t c p) (tr : ClockTrace owner R seed time u s b) :
    p.Pairwise (fun a z => time a.2<time z.2) := by
  induction path with
  | stop => exact List.Pairwise.nil
  | ring hr ha hw first tail ih =>
    have next := ClockTrace.ring tr hr ha hw first
    have stamps := (journey_times owner R seed time pos distinct tail next).2.1
    exact List.pairwise_cons.mpr ⟨fun e he => (stamps e he).1,ih next⟩

noncomputable def ringsBefore (time : E → ℝ) (p : List (E × E)) (v : ℝ) :=
  (p.filter (fun e => decide (time e.2<v))).length

omit [Fintype E] [DecidableEq E] in
theorem rings_at_pair (time : E → ℝ) {p : List (E × E)}
    (ordered : p.Pairwise (fun a z => time a.2<time z.2)) {a : E × E} (ha : a∈p) :
    ringsBy time p (time a.2)=ringsBefore time p (time a.2)+1 := by
  induction p with
  | nil => simp at ha
  | cons e t ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp ordered
    rcases List.mem_cons.mp ha with rfl|mem
    · have none (pred : E × E → Bool) (h : ∀ b∈t,¬pred b) : t.filter pred=[] := List.filter_eq_nil_iff.mpr h
      have le := none (fun b => decide (time b.2≤time a.2)) (fun b hb => by simpa using not_le_of_gt (first _ hb))
      have lt := none (fun b => decide (time b.2<time a.2)) (fun b hb => by simpa using not_lt_of_ge (first _ hb).le)
      simp [ringsBy,ringsBefore,le,lt]
    · have cnt := ih tail mem
      have lt := first _ mem
      simpa [ringsBy,ringsBefore,lt,lt.le] using congrArg (fun n : ℕ => n+1) cnt

/-- At every actual partner time, W drops by exactly two. This includes the
    fictitious final reservation and compares the left and right counts. -/
theorem physical_jumps {n : ℕ} [Nonempty (Fin n)] (owner : Fin n → V) (R : V → ℕ) (seed : Finset V)
    (k : ℕ) (even : n=2*k) :
    ∀ᵐ time ∂Measure.pi (fun _ : Fin n => lifetime),
      let p := activePrefix owner R seed k ∅ (priorityList (Tuple.sort time))
      ∀ a∈p, (n:ℤ)-1-2*(ringsBy time p (time a.2):ℤ)=
        ((n:ℤ)-1-2*(ringsBefore time p (time a.2):ℤ))-2 := by
  filter_upwards [stopped_exploration owner R seed k even,clocks_positive n,clocks_injective n] with time h pos inj
  obtain ⟨τ,s,b,p,path,_,eq,_⟩ := h
  dsimp only; rw [←eq]
  have ordered := strictly_ordered_rings owner R seed time pos inj path ClockTrace.start
  intro a ha
  rw [rings_at_pair time ordered ha]
  push_cast; ring

end GTAll.ClockQueue
