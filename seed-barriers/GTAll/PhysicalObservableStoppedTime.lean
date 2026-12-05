import GTAll.PhysicalMarkSetStoppingTest
namespace GTAll.ClockQueue
open GTAll.Clocks GTAll.Pairing MeasureTheory Finset Set
variable {n : ℕ} [Nonempty (Fin n)] {V : Type*} [Fintype V] [DecidableEq V]

private theorem terminal_is_report {E : Type*} (w : E → ℝ) (u : ℝ) (p : List (E × E)) :
    finish w u p=u ∨ ∃ e∈p,w e.2=finish w u p := by
  induction p generalizing u with
  | nil => exact Or.inl rfl
  | cons a p ih =>
    right
    rcases ih (w a.2) with h|⟨e,mem,h⟩
    · exact ⟨a,List.mem_cons_self,h.symm⟩
    · exact ⟨e,List.mem_cons_of_mem _ mem,h⟩

noncomputable def lastReportedDate (owner : Fin n → V) (R : V → ℕ) (seed : Finset V)
    (k : ℕ) (t : NNReal) (w : Fin n → ℝ) := univ.sup' univ_nonempty
      (fun e : Fin n × Fin n => if 0<observedMarkCounts owner R seed k t w e
        then reportedMarkDate owner R seed k e t w else 0)

theorem last_reported_date_adapted (owner : Fin n → V) (R : V → ℕ) (seed : Finset V) (k : ℕ) :
    Adapted (markedRingFiltration owner R seed k) (lastReportedDate owner R seed k) := by
  intro t
  apply Measurable.stronglyMeasurable
  apply measurable_of_Iic
  intro z
  let value := fun e (w : Fin n → ℝ) => if 0<observedMarkCounts owner R seed k t w e
    then reportedMarkDate owner R seed k e t w else 0
  have m (e) : Measurable[markedRingFiltration owner R seed k t] (value e) :=
    Measurable.ite (measurableSet_lt measurable_const (observed_mark_coordinate owner R seed k e t))
      (reported_mark_dates_adapted owner R seed k e t).measurable measurable_const
  have eq : lastReportedDate owner R seed k t ⁻¹' Iic z=⋂ e,(value e) ⁻¹' Iic z := by
    ext w;simp [lastReportedDate,sup'_le_iff,value]
  rw [eq];exact MeasurableSet.iInter (fun e => m e measurableSet_Iic)

theorem original_stopped_calendar_observable (owner : Fin n → V) (R : V → ℕ) (seed : Finset V)
    (k : ℕ) (even : n=2*k) (t : NNReal) :
    ∃ T : (Fin n → ℝ) → ℝ,Measurable[markedRingFiltration owner R seed k t] T ∧
      T=ᵐ[clockProduct n] (fun w => min (t:ℝ) (haltTime owner R seed k w)) := by
  obtain ⟨A,mA,stop⟩ := physical_stop_observable_version owner R seed k even t
  classical
  refine ⟨fun w => if w∈A then lastReportedDate owner R seed k t w else t,
    Measurable.ite mA (last_reported_date_adapted owner R seed k t).measurable measurable_const,?_⟩
  filter_upwards [stop,stopped_exploration owner R seed k even,clocks_positive n,clocks_injective n] with w test run pos inj
  obtain ⟨τ,c,d,p,path,_,same,_⟩ := run
  have finishEq := journey_finish path
  have T : haltTime owner R seed k w=τ := by rw [haltTime,←same,finishEq]
  have eq : w∈A ↔ τ≤t := by rw [←T];exact iff_of_eq test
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
    · rcases terminal_is_report w 0 p with zero|⟨e,mem,he⟩
      · let e : Fin n × Fin n := Classical.choice inferInstance
        apply le_trans _ (Finset.le_sup' _ (mem_univ e))
        rw [value,←finishEq,zero]
        split <;> simp [le_of_lt (pos _)]
      · apply le_trans _ (Finset.le_sup' _ (mem_univ e))
        rw [value,if_pos mem,he,finishEq]
  · simp [eq,done,T,min_eq_left (le_of_not_ge done)]
end GTAll.ClockQueue
