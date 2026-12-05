import GTAll.PhysicalObservableStoppedTime
namespace GTAll.ClockQueue
open MeasureTheory Finset GTAll.Clocks

theorem stage_exposure_telescopes {E : Type*} (w : E → ℝ) (p : List (E × E)) (t u b : ℝ)
    {f F : ℝ → ℝ} (cf : Continuous f) (df : ∀ x,HasDerivAt F (f x) x) :
    let T := min t (finish w u p)
    stageExposureSum w f t u b p=b*(F T-F (min t u))-
      2*(p.map (fun e => F T-F (min t (w e.2)))).sum := by
  induction p generalizing u b with
  | nil => simp [stageExposureSum,finish]
  | cons e p ih =>
    intro T
    have step := ih (w e.2) (b-2)
    dsimp only at step
    have cost := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=min t u) (b:=min t (w e.2))
      (fun x _ => df x) (cf.intervalIntegrable _ _)
    rw [stageExposureSum,cost,step,List.map_cons,List.sum_cons]
    change _=b*(F (min t (finish w (w e.2) p))-F (min t u))-
      2*((F (min t (finish w (w e.2) p))-F (min t (w e.2)))+
        (p.map (fun a => F (min t (finish w (w e.2) p))-F (min t (w a.2)))).sum)
    ring

theorem sum_count_times {n : ℕ} (p : List (Fin n × Fin n)) (f : Fin n × Fin n → ℝ) :
    (p.map f).sum=∑ e,(p.count e:ℝ)*f e := by
  induction p with
  | nil => simp
  | cons a p ih =>
    have sc (e : Fin n × Fin n) : ((a::p).count e:ℝ)*f e=(if e=a then f a else 0)+(p.count e:ℝ)*f e := by
      by_cases same : e=a
      · subst e;simp [List.count_cons,add_mul,add_comm]
      · simp [List.count_cons,same,Ne.symm same]
    simp only [List.map_cons,List.sum_cons,ih,sc,sum_add_distrib]
    simp

theorem observable_weighted_jump {n : ℕ} [Nonempty (Fin n)] {V : Type*} [Fintype V] [DecidableEq V]
    (owner : Fin n → V) (R : V → ℕ) (seed : Finset V) (k : ℕ) (t : NNReal) (g : ℝ → ℝ) (cg : Continuous g) :
    ∃ Y : (Fin n → ℝ) → ℝ, Measurable[markedRingFiltration owner R seed k t] Y ∧
      ∀ᵐ w ∂clockProduct n,Y w=
        ((activePrefix owner R seed k ∅ (priorityList (Tuple.sort w))).map
          (fun e => if w e.2≤(t:ℝ) then g (w e.2) else 0)).sum := by
  refine ⟨fun w => ∑ e,observedMarkCounts owner R seed k t w e*g (reportedMarkDate owner R seed k e t w),?_,?_⟩
  · exact Finset.measurable_sum _ fun e _ => (observed_mark_coordinate owner R seed k e t).mul
      (cg.measurable.comp (reported_mark_dates_adapted owner R seed k e t).measurable)
  · filter_upwards [clocks_positive n] with w pos
    rw [sum_count_times]
    apply sum_congr rfl
    intro e _
    by_cases mem : e∈activePrefix owner R seed k ∅ (priorityList (Tuple.sort w))
    · by_cases done : w e.2≤(t:ℝ) <;> simp [observedMarkCounts,reportedMarkDate,mem,done,
        max_eq_right (pos _).le,min_eq_right]
    · simp [observedMarkCounts,mem,List.count_eq_zero_of_not_mem mem]

theorem actual_integrated_intensity_observable {n : ℕ} [Nonempty (Fin n)] {V : Type*} [Fintype V] [DecidableEq V]
    (owner : Fin n → V) (R : V → ℕ) (seed : Finset V) (k : ℕ) (even : n=2*k)
    (t : NNReal) {f F : ℝ → ℝ} (cf : Continuous f) (df : ∀ x,HasDerivAt F (f x) x) :
    ∃ Y : (Fin n → ℝ) → ℝ,Measurable[markedRingFiltration owner R seed k t] Y ∧
      ∀ᵐ w ∂clockProduct n,Y w=
        ∫ x in (0:ℝ)..min (t:ℝ) (haltTime owner R seed k w),
          f x*((n:ℝ)-1-2*ringsBefore w (activePrefix owner R seed k ∅ (priorityList (Tuple.sort w))) x) := by
  obtain ⟨T,mT,hT⟩ := original_stopped_calendar_observable owner R seed k even t
  have cF := continuous_iff_continuousAt.mpr (fun u => (df u).continuousAt)
  let S := fun w => ∑ e,observedMarkCounts owner R seed k t w e*
      (F (T w)-F (reportedMarkDate owner R seed k e t w))
  have mS : Measurable[markedRingFiltration owner R seed k t] S := Finset.measurable_sum _ fun e _ =>
    (observed_mark_coordinate owner R seed k e t).mul ((cF.measurable.comp mT).sub
      (cF.measurable.comp (reported_mark_dates_adapted owner R seed k e t).measurable))
  refine ⟨fun w => ((n:ℝ)-1)*(F (T w)-F 0)-2*S w,
    (measurable_const.mul ((cF.measurable.comp mT).sub measurable_const)).sub (measurable_const.mul mS),?_⟩
  filter_upwards [hT,original_stopped_weighted_exposure owner R seed k even,clocks_positive n,
    clocks_injective n,stopped_exploration owner R seed k even] with w eq int pos inj run
  obtain ⟨τ,c,d,p,path,_,same,_⟩ := run
  have fin := journey_finish path
  have halt : haltTime owner R seed k w=τ := by rw [haltTime,←same,fin]
  have maxT : T w=min (t:ℝ) τ := eq.trans (congrArg (min (t:ℝ)) halt)
  have future := (journey_times owner R seed w pos inj path ClockTrace.start).2.1
  rw [int f cf t t.coe_nonneg,←same,stage_exposure_telescopes w p t 0 ((n:ℝ)-1) cf df,fin,
    min_eq_right t.coe_nonneg,←maxT]
  congr 2
  rw [sum_count_times]
  apply sum_congr rfl
  intro e _
  change observedMarkCounts owner R seed k t w e*(F (T w)-F (reportedMarkDate owner R seed k e t w))=_
  by_cases mem : e∈p
  · by_cases done : w e.2≤(t:ℝ)
    · simp [observedMarkCounts,reportedMarkDate,←same,mem,done,max_eq_right (pos _).le,min_eq_right done]
    · have ahead := (le_of_not_ge done).trans (future e mem).2
      simp [observedMarkCounts,reportedMarkDate,←same,mem,done,maxT,min_eq_left ahead,
        min_eq_left (le_of_not_ge done)]
  · simp [observedMarkCounts,←same,mem,List.count_eq_zero_of_not_mem mem]
end GTAll.ClockQueue
