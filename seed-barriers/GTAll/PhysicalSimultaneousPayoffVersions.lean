import GTAll.PhysicalSimultaneousStoppedTime
import GTAll.PhysicalExposureTelescoping
namespace GTAll.ClockQueue
open MeasureTheory Finset GTAll.Clocks
theorem simultaneous_weighted_jump {n : ℕ} [Nonempty (Fin n)] {V : Type*} [Fintype V] [DecidableEq V]
    (owner : Fin n → V) (R : V → ℕ) (seed : Finset V) (k : ℕ) (g : ℝ → ℝ) (cg : Continuous g) :
    ∃ Y : NNReal → (Fin n → ℝ) → ℝ,Adapted (markedRingFiltration owner R seed k) Y ∧
      ∀ᵐ w ∂clockProduct n,∀ t : NNReal,Y t w=
        ((activePrefix owner R seed k ∅ (priorityList (Tuple.sort w))).map
          (fun e => if w e.2≤(t:ℝ) then g (w e.2) else 0)).sum := by
  refine ⟨fun t w => ∑ e,observedMarkCounts owner R seed k t w e*g (reportedMarkDate owner R seed k e t w),?_,?_⟩
  · intro t
    apply Measurable.stronglyMeasurable
    exact Finset.measurable_sum _ fun e _ => (observed_mark_coordinate owner R seed k e t).mul
      (cg.measurable.comp (reported_mark_dates_adapted owner R seed k e t).measurable)
  · filter_upwards [clocks_positive n] with w pos
    intro t
    rw [sum_count_times]
    apply sum_congr rfl
    intro e _
    by_cases mem : e∈activePrefix owner R seed k ∅ (priorityList (Tuple.sort w))
    · by_cases done : w e.2≤(t:ℝ) <;> simp [observedMarkCounts,reportedMarkDate,mem,done,
        max_eq_right (pos _).le,min_eq_right]
    · simp [observedMarkCounts,mem,List.count_eq_zero_of_not_mem mem]

theorem simultaneous_weighted_exposure {n : ℕ} [Nonempty (Fin n)] {V : Type*} [Fintype V] [DecidableEq V]
    (owner : Fin n → V) (R : V → ℕ) (seed : Finset V) (k : ℕ) (even : n=2*k)
    {f F : ℝ → ℝ} (cf : Continuous f) (df : ∀ x,HasDerivAt F (f x) x) :
    ∃ Y : NNReal → (Fin n → ℝ) → ℝ,Adapted (markedRingFiltration owner R seed k) Y ∧
      ∀ᵐ w ∂clockProduct n,∀ t : NNReal,Y t w=
        ∫ x in (0:ℝ)..min (t:ℝ) (haltTime owner R seed k w),
          f x*((n:ℝ)-1-2*ringsBefore w (activePrefix owner R seed k ∅ (priorityList (Tuple.sort w))) x) := by
  obtain ⟨T,mT,hT⟩ := simultaneous_stopped_calendar owner R seed k even
  have cF := continuous_iff_continuousAt.mpr (fun u => (df u).continuousAt)
  let S := fun (t : NNReal) w => ∑ e,observedMarkCounts owner R seed k t w e*
      (F (T t w)-F (reportedMarkDate owner R seed k e t w))
  have mS (t : NNReal) : Measurable[markedRingFiltration owner R seed k t] (S t) := Finset.measurable_sum _ fun e _ =>
    (observed_mark_coordinate owner R seed k e t).mul ((cF.measurable.comp (mT t).measurable).sub
      (cF.measurable.comp (reported_mark_dates_adapted owner R seed k e t).measurable))
  refine ⟨fun t w => ((n:ℝ)-1)*(F (T t w)-F 0)-2*S t w,
    fun t => ((measurable_const.mul ((cF.measurable.comp (mT t).measurable).sub measurable_const)).sub (measurable_const.mul (mS t))).stronglyMeasurable,?_⟩
  filter_upwards [hT,original_stopped_weighted_exposure owner R seed k even,clocks_positive n,
    clocks_injective n,stopped_exploration owner R seed k even] with w eq int pos inj run
  intro t
  obtain ⟨τ,c,d,p,path,_,same,_⟩ := run
  have fin := journey_finish path
  have halt : haltTime owner R seed k w=τ := by rw [haltTime,←same,fin]
  have maxT : T t w=min (t:ℝ) τ := (eq t).trans (congrArg (min (t:ℝ)) halt)
  have future := (journey_times owner R seed w pos inj path ClockTrace.start).2.1
  rw [int f cf t t.coe_nonneg,←same,stage_exposure_telescopes w p t 0 ((n:ℝ)-1) cf df,fin,
    min_eq_right t.coe_nonneg,←maxT]
  congr 2
  rw [sum_count_times]
  apply sum_congr rfl
  intro e _
  change observedMarkCounts owner R seed k t w e*(F (T t w)-F (reportedMarkDate owner R seed k e t w))=_
  by_cases mem : e∈p
  · by_cases done : w e.2≤(t:ℝ)
    · simp [observedMarkCounts,reportedMarkDate,←same,mem,done,max_eq_right (pos _).le,min_eq_right done]
    · have ahead := (le_of_not_ge done).trans (future e mem).2
      simp [observedMarkCounts,reportedMarkDate,←same,mem,done,maxT,min_eq_left ahead,
        min_eq_left (le_of_not_ge done)]
  · simp [observedMarkCounts,←same,mem,List.count_eq_zero_of_not_mem mem]
end GTAll.ClockQueue
