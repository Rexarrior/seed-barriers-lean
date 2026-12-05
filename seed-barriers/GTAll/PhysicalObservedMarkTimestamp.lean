import GTAll.PhysicalMarkedRingFiltration
namespace GTAll.ClockQueue
open GTAll.Pairing GTAll.Clocks MeasureTheory Set
variable {n : ℕ} [Nonempty (Fin n)] {V : Type*} [Fintype V] [DecidableEq V]

/-- Reported timestamp of an oriented mark, clipped at the horizon for
undisclosed marks and at zero on null negative clock arrays. -/
noncomputable def reportedMarkDate (owner : Fin n → V) (R : V → ℕ) (seed : Finset V) (k : ℕ)
    (e : Fin n × Fin n) (t : NNReal) (w : Fin n → ℝ) : ℝ :=
  if e∈activePrefix owner R seed k ∅ (priorityList (Tuple.sort w))
    then min (t:ℝ) (max 0 (w e.2)) else t

theorem observed_mark_coordinate (owner : Fin n → V) (R : V → ℕ) (seed : Finset V)
    (k : ℕ) (e : Fin n × Fin n) (t : NNReal) :
    Measurable[markedRingFiltration owner R seed k t] (fun w => observedMarkCounts owner R seed k t w e) :=
  (measurable_pi_apply e).comp (observed_mark_counts_adapted owner R seed k t).measurable

theorem reported_mark_dates_adapted (owner : Fin n → V) (R : V → ℕ) (seed : Finset V)
    (k : ℕ) (e : Fin n × Fin n) :
    Adapted (markedRingFiltration owner R seed k) (reportedMarkDate owner R seed k e) := by
  intro t
  apply Measurable.stronglyMeasurable
  apply measurable_of_Iic
  intro z
  by_cases after : (t:ℝ)≤z
  · have all : reportedMarkDate owner R seed k e t ⁻¹' Iic z=univ := by
      ext w
      simp only [mem_preimage,mem_Iic,mem_univ,iff_true]
      unfold reportedMarkDate;split
      · exact (min_le_left _ _).trans after
      · exact after
    rw [all];exact @MeasurableSet.univ _ (markedRingFiltration owner R seed k t)
  by_cases neg : z<0
  · have empty : reportedMarkDate owner R seed k e t ⁻¹' Iic z=∅ := by
      ext w
      simp only [mem_preimage,mem_Iic,Set.not_mem_empty,iff_false]
      apply not_le_of_gt
      unfold reportedMarkDate;split
      · exact neg.trans_le (le_min t.coe_nonneg (le_max_left _ _))
      · exact neg.trans_le t.coe_nonneg
    rw [empty];exact @MeasurableSet.empty _ (markedRingFiltration owner R seed k t)
  let s : NNReal := ⟨z,le_of_not_gt neg⟩
  have st : s≤t := (lt_of_not_ge after).le
  have eq : reportedMarkDate owner R seed k e t ⁻¹' Iic z=
      {w | 0<observedMarkCounts owner R seed k s w e} := by
    ext w
    let p := activePrefix owner R seed k ∅ (priorityList (Tuple.sort w))
    change (if e∈p then min (t:ℝ) (max 0 (w e.2)) else t)≤z ↔
      0<(if w e.2≤z then (p.count e:ℝ) else 0)
    by_cases seen : e∈p
    · have cnt : (0:ℝ)<p.count e := by exact_mod_cast List.count_pos_iff.mpr seen
      by_cases early : w e.2≤z
      · simp [seen,early,cnt,le_of_not_gt neg,(min_le_right (t:ℝ) (max 0 (w e.2))).trans (max_le s.coe_nonneg early)]
      · have late : z<min (t:ℝ) (max 0 (w e.2)) := lt_min (lt_of_not_ge after)
          ((lt_of_not_ge early).trans_le (le_max_right _ _))
        simp [seen,early,not_le_of_gt late]
    · simp [seen,after,List.count_eq_zero_of_not_mem seen]
  rw [eq]
  exact (markedRingFiltration owner R seed k).mono st _ (measurableSet_lt measurable_const (observed_mark_coordinate owner R seed k e s))
end GTAll.ClockQueue
