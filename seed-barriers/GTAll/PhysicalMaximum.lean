import GTAll.PhysicalScore

namespace GTAll.Clocks

open MeasureTheory GTAll.ClockQueue GTAll.Pairing Set

private theorem records_prefix {E V : Type*} [DecidableEq E] [Fintype V] [DecidableEq V]
    (owner : E → V) (R : V → ℕ) (seed : Finset V) (b : Finset E) (p : List ((E × E) × ℝ)) :
    stopRecords owner R seed b p <+: p := by
  induction p generalizing b with
  | nil => rfl
  | cons e p ih =>
    by_cases live : owner e.1.1∈active owner R seed b
    · simp [stopRecords,live,ih]
    · simp [stopRecords,live]

/-- The original stopped physical queue and the signed score on the
    product-distributed trace agree up to and including the true last pairing. -/
theorem physical_score_law {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ) [Nonempty (Fin (endCount k))]
    (owner : Fin (endCount k) → V) (R : V → ℕ) (seed : Finset V) :
    ∃ T : (Fin (endCount k) → ℝ) → TimeTrace k,
      MeasurePreserving T (clockProduct (endCount k)) (traceLaw k) ∧
      ∀ᵐ time ∂clockProduct (endCount k),
        let p := activePrefix owner R seed k ∅ (priorityList (Tuple.sort time))
        ∀ u∈Icc 0 (finish time 0 p),observedScore (endCount k) k 0 u (T time)=
          Real.exp (2*u)*((endCount k:ℝ)-1-2*(ringsBy time p u:ℝ))-((endCount k:ℝ)-1) := by
  let reserve := reserveEnd owner R seed
  let update := addMark owner R seed
  let valid := reserve_valid owner R seed
  let labels := Function.Embedding.refl (Fin (endCount k))
  let dec := decodeTrace reserve update valid k ∅ labels
  obtain ⟨T,law,eq⟩ := physical_transcript_law k owner R seed
  refine ⟨T,law,?_⟩
  filter_upwards [eq,law.quasiMeasurePreserving.tendsto_ae.eventually (positive_trace_ae k)] with time physical hp
  let p := activePrefix owner R seed k ∅ (priorityList (Tuple.sort time))
  have stop : stopRecords owner R seed ∅ (dec (T time))=withGaps time 0 p := physical.2
  have sublist : withGaps time 0 p <+: dec (T time) := stop ▸ records_prefix owner R seed ∅ (dec (T time))
  dsimp only
  intro u hu
  have terminal : u≤0+((withGaps time 0 p).map Prod.snd).sum := by rw [observed_halt]; exact hu.2
  have same := observed_score_prefix reserve update valid (endCount k) k ∅ labels (T time) hp _ sublist 0 u hu.1 terminal
  simpa only [observed_count] using same

theorem score_controls_queue {M W u e : ℝ} (hu : 0≤u) (he : 0≤e)
    (bound : |Real.exp (2*u)*W-(M-1)|≤e) : |W-M*Real.exp (-2*u)|≤e+1 := by
  have x : 0≤Real.exp (-2*u) := (Real.exp_pos _).le
  have x1 : Real.exp (-2*u)≤1 := Real.exp_le_one_iff.mpr (by linarith)
  have id : W-M*Real.exp (-2*u)=Real.exp (-2*u)*((Real.exp (2*u)*W-(M-1))-1) := by
    have prod : Real.exp (-2*u)*Real.exp (2*u)=1 := by rw [←Real.exp_add,show -2*u+2*u=0 by ring,Real.exp_zero]
    linear_combination -W * prod
  rw [id,abs_mul,abs_of_nonneg x]
  apply (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add bound (show |(1:ℝ)|≤1 by norm_num))) x).trans
  exact mul_le_of_le_one_left (by linarith) x1

theorem physical_maximum {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ) [Nonempty (Fin (endCount k))]
    (owner : Fin (endCount k) → V) (R : V → ℕ) (seed : Finset V) {r e : ℝ} (hr : 0≤r) (he : 0<e) :
    let M := (endCount k:ℝ)
    (clockProduct (endCount k)).real {time |
      let p := activePrefix owner R seed k ∅ (priorityList (Tuple.sort time))
      ∃ u∈Icc 0 r,u≤finish time 0 p ∧ e+1< |(M-1-2*(ringsBy time p u:ℝ))-M*Real.exp (-2*u)|}≤
      2*Real.exp (-(e^2)/(2*(4*Real.exp (4*r)*M*r+2*Real.exp (2*r)*e/3))) := by
  let M := (endCount k:ℝ)
  let P := clockProduct (endCount k)
  let A := {p : TimeTrace k | ∃ u∈Icc 0 r,e< |observedScore M k 0 u p|}
  obtain ⟨T,law,id⟩ := physical_score_law k owner R seed
  have pull : P.real (T ⁻¹' A)≤(traceLaw k).real A := ENNReal.toReal_mono (measure_ne_top _ _)
    ((Measure.le_map_apply law.aemeasurable A).trans_eq (congrArg (fun μ : Measure (TimeTrace k) => μ A) law.map_eq))
  have k0 : 0<k := by
    by_contra! eq
    have n : endCount k=0 := by rw [endCount_eq]; omega
    have j := (Classical.arbitrary (Fin (endCount k))).isLt; omega
  apply le_trans (ENNReal.toReal_mono (measure_ne_top P (T ⁻¹' A)) (measure_mono_ae ?_)) (pull.trans ?_)
  · filter_upwards [id] with time same
    rintro ⟨u,hu,stopped,large⟩
    refine ⟨u,hu,lt_of_not_ge (fun small => (not_lt_of_ge ?_) large)⟩
    rw [same u ⟨hu.1,stopped⟩] at small
    exact score_controls_queue hu.1 he.le small
  · rcases hr.eq_or_lt with rfl|pos
    · change (traceLaw k).real {p | ∃ u∈Icc (0:ℝ) 0,e< |observedScore M k 0 u p|}≤_
      rw [maximum_zero he.le k]; positivity
    · exact absolute_maximum pos he k k0

end GTAll.Clocks
