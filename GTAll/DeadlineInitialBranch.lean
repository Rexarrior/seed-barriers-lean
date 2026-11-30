import GTAll.DeadlineCalendarRealization

namespace GTAll.Service
open Finset GTAll.Clocks
open Classical
local instance (priority := 2000) deadlineCalendarFinEq {n : ℕ} : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq
variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]

omit [Fintype V] in
private theorem initial_birthday (M : Model V C) (order : List (C × V)) (b : Edges V) (v : V)
    (y : ℝ) (born : birth M.seed M.threshold b (initial order (∅ : Finset C)).history v=some y) : y=0 := by
  classical
  by_cases seed : v∈M.seed
  · simpa [birth,seed] using born.symm
  · unfold birth at born
    simp only [seed,if_false] at born
    split at born
    · obtain ⟨a,last,eq⟩ := Option.map_eq_some_iff.mp born
      have mem : a∈(initial order (∅ : Finset C)).history := by
        obtain ⟨front,full⟩ := List.getLast?_eq_some_iff.mp last
        have atEnd : a∈parents M.threshold b (initial order ∅).history v := by simp [full]
        exact List.mem_filter.mp (List.mem_of_mem_take atEnd) |>.1
      obtain ⟨w,_,ev⟩ := List.mem_map.mp mem
      simp [←eq,←ev]
    · contradiction

omit [Fintype V] in
/-- The zero-time ordinary graph traversal leaves every outside label's
initial residual equal to its assigned original exponential duration. -/
theorem initial_residual_vector (M : Model V C) (order : List (C × V)) (b : Edges V)
    {n : ℕ} (e : Fin n ↪ V) : residualVector M b (initial order ∅) 0 e=fun i => M.delay (e i) := by
  funext i; by_cases slow : e i∈M.slow
  · cases born : birth M.seed M.threshold b (initial order (∅ : Finset C)).history (e i) with
    | none => simp [residualVector,slow,calendarResidual,born]
    | some y => simp [residualVector,slow,calendarResidual,born,initial_birthday M order b _ y born]
  · simp [residualVector,slow]

omit [Fintype V] in
/-- The plan admission test depends only on the initial data and original
graph bits. In particular it is constant in the numerical durations. -/
theorem calendar_plan_ignores_delays (M : Model V C) (d : V → ℝ) (b : Edges V)
    {n h : ℕ} (s : CalendarBranch n h) (e : Fin n ↪ V) (guide : State V C) :
    fitsCalendar (withDelay M d) b s e guide ↔ fitsCalendar M b s e guide := by
  induction s generalizing guide with
  | stop => rfl
  | step j A tail ih => exact and_congr_right' (and_congr_right' (and_congr_right'
      (and_congr_right' (and_congr_right' (ih _ _)))))

/-- All genuine service labels and times along a fixed edge/seed
environment's admissible branch, directly from the original duration
coordinates. The branch is fixed before sampling those coordinates. -/
theorem original_initial_branch {n h : ℕ} (M : Model (Fin n) C) (g : Geometry M)
    (b : Edges (Fin n)) (order : List (C × Fin n))
    (seeded : ∀ a∈order,M.component a.2=some a.1) (nod : M.deadline=none)
    (s : CalendarBranch n h) (fits : fitsCalendar M b s (Function.Embedding.refl _) (initial order ∅))
    (d : Fin n → ℝ) (win : d∈s.occurs) :
    (bundles (withDelay M d) ∅ ∅ b h (initial order ∅)).map (fun q => (q.source.vertex,q.source.time))=
      visitCalendar s (Function.Embedding.refl _) d 0 := by
  let D := withDelay M d
  have geom : Geometry D := ⟨g.slow,g.walk_mem,g.walk_nodup⟩
  have disj := initial_no_slow D geom order seeded ∅
  apply original_calendar_realization D geom b nod s _ (initial order ∅) (initial order ∅) 0 d
    ((calendar_plan_ignores_delays M d b s _ _).mpr fits) rfl rfl rfl _ _ win
  · intro i hi mem
    have both := Finset.mem_inter.mpr ⟨hi,show i∈labels (initial order (∅ : Finset C)).history from List.mem_toFinset.mpr mem⟩
    rw [disj] at both; simp at both
  · exact (initial_residual_vector D order b (Function.Embedding.refl _)).symm

end GTAll.Service
