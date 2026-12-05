import GTAll.PhysicalObservableStoppedTime
namespace GTAll.ClockQueue
open GTAll.Clocks GTAll.Pairing MeasureTheory Finset Set
variable {V : Type*} [Fintype V] [DecidableEq V]
private theorem terminal_report_for_uniform {E : Type*} (w : E → ℝ) (u : ℝ) (p : List (E × E)) :
    finish w u p=u ∨ ∃ e∈p,w e.2=finish w u p := by
  induction p generalizing u with
  | nil => exact Or.inl rfl
  | cons a p ih =>
    right
    rcases ih (w a.2) with h|⟨e,mem,h⟩
    · exact ⟨a,List.mem_cons_self,h.symm⟩
    · exact ⟨e,List.mem_cons_of_mem _ mem,h⟩

theorem simultaneous_extinction_events {n : ℕ} [Nonempty (Fin n)] (owner : Fin n → V)
    (R : V → ℕ) (seed : Finset V) (k : ℕ) (even : n=2*k) :
    ∃ A : NNReal → Set (Fin n → ℝ),(∀ t,MeasurableSet[markedRingFiltration owner R seed k t] (A t)) ∧
      ∀ᵐ w ∂clockProduct n,∀ t : NNReal,w∈A t ↔ haltTime owner R seed k w≤t := by
  let test := exhaustedBySet owner R seed univ ∅
  refine ⟨fun t => {w | test (announcedMarks owner R seed k t w)},?_,?_⟩
  · intro t
    let seen := announcedMarks owner R seed k t
    change MeasurableSet[markedRingFiltration owner R seed k t] {w | test (seen w)}
    have eq : {w | test (seen w)}=⋃ S : Finset (Fin n × Fin n),⋃ (_ : test S),{w | seen w=S} := by
      ext w;simp only [mem_setOf_eq,mem_iUnion,exists_prop];constructor
      · intro h;exact ⟨seen w,h,rfl⟩
      · rintro ⟨S,hs,eq⟩;exact eq ▸ hs
    rw [eq]
    exact MeasurableSet.iUnion fun S => MeasurableSet.iUnion fun _ => announced_set_measurable owner R seed k t S
  · filter_upwards [physical_halt_decided_by_marked_prefix owner R seed k even,
      stopped_exploration owner R seed k even,clocks_positive n,clocks_injective n] with w stop run pos inj
    intro t
    let seen := announcedMarks owner R seed k t
    obtain ⟨τ,c,d,p,path,_,same,_⟩ := run
    have ord := strictly_ordered_rings owner R seed w pos inj path ClockTrace.start
    have view : (p.takeWhile (fun e => decide (w e.2≤(t:ℝ)))).toFinset=seen w := by
      rw [visible_pairs_filter p (ord.imp (fun h => h.le)) t]
      ext e
      simp only [List.mem_toFinset,List.mem_filter,decide_eq_true_eq,seen,announcedMarks,Finset.mem_filter,mem_univ,true_and]
      simp only [observedMarkCounts,←same]
      by_cases hit : w e.2≤(t:ℝ)
      · simp [hit,List.count_pos_iff]
      · simp [hit]
    have obs := stop (t:ℝ) t.coe_nonneg
    dsimp only at obs
    rw [←same,halt_depends_on_seen_set,view] at obs
    exact obs.symm

variable {n : ℕ} [Nonempty (Fin n)]
theorem simultaneous_stopped_calendar (owner : Fin n → V) (R : V → ℕ) (seed : Finset V)
    (k : ℕ) (even : n=2*k) :
    ∃ T : NNReal → (Fin n → ℝ) → ℝ,Adapted (markedRingFiltration owner R seed k) T ∧
      ∀ᵐ w ∂clockProduct n,∀ t : NNReal,T t w=min (t:ℝ) (haltTime owner R seed k w) := by
  obtain ⟨A,mA,stop⟩ := simultaneous_extinction_events owner R seed k even
  classical
  refine ⟨fun t w => if w∈A t then lastReportedDate owner R seed k t w else t,
    fun t => (Measurable.ite (mA t) (last_reported_date_adapted owner R seed k t).measurable measurable_const).stronglyMeasurable,?_⟩
  filter_upwards [stop,stopped_exploration owner R seed k even,clocks_positive n,clocks_injective n] with w test run pos inj
  intro t
  obtain ⟨τ,c,d,p,path,_,same,_⟩ := run
  have finishEq := journey_finish path
  have T : haltTime owner R seed k w=τ := by rw [haltTime,←same,finishEq]
  have eq : w∈A t ↔ τ≤t := by rw [←T];exact test t
  by_cases done : τ≤t
  · rw [if_pos (eq.mpr done),T,min_eq_right done]
    have stamps := journey_times owner R seed w pos inj path ClockTrace.start
    have value (e : Fin n × Fin n) :
        (if 0<observedMarkCounts owner R seed k t w e then reportedMarkDate owner R seed k e t w else 0)=
          (if e∈p then w e.2 else 0) := by
      by_cases mem : e∈p
      · have early := (stamps.2.1 e mem).2.trans done
        have live : 0<(p.count e:ℝ) := by exact_mod_cast List.count_pos_iff.mpr mem
        simp [observedMarkCounts,reportedMarkDate,←same,mem,early,live,min_eq_right early,max_eq_right (pos _).le]
      · simp [observedMarkCounts,reportedMarkDate,←same,mem,List.count_eq_zero_of_not_mem mem]
    unfold lastReportedDate
    apply le_antisymm
    · apply Finset.sup'_le
      intro e _;rw [value]
      split
      next hm => exact (stamps.2.1 _ hm).2
      next => exact stamps.1
    · rcases terminal_report_for_uniform w 0 p with zero|⟨e,mem,he⟩
      · let e : Fin n × Fin n := Classical.choice inferInstance
        apply le_trans _ (Finset.le_sup' _ (mem_univ e))
        rw [value,←finishEq,zero]
        split <;> simp [le_of_lt (pos _)]
      · apply le_trans _ (Finset.le_sup' _ (mem_univ e))
        rw [value,if_pos mem,he,finishEq]
  · simp [eq,done,T,min_eq_left (le_of_not_ge done)]
end GTAll.ClockQueue
