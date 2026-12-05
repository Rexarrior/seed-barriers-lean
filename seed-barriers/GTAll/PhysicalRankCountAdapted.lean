import GTAll.PhysicalRankCalendarFiltration
namespace GTAll.Clocks
open MeasureTheory Finset Set

noncomputable def countAtRank {k : ℕ} (i : Fin k) (t : NNReal) (w : Fin k → ℝ) : ℝ :=
  if rankFinish w i≤t then 1 else 0

noncomputable def exposureAtRank {k : ℕ} (i : Fin k) (t : NNReal) (w : Fin k → ℝ) :=
  min (t:ℝ) (rankFinish w i)-min (t:ℝ) (rankEntry w i)

noncomputable def netAtRank {k : ℕ} (i : Fin k) (t : NNReal) (w : Fin k → ℝ) :=
  countAtRank i t w-((otherPartners i:ℝ)+1)*exposureAtRank i t w

theorem rank_entry_nonneg {k : ℕ} (w : Fin k → ℝ) (i : Fin k) : 0≤rankEntry w i :=
  Finset.sum_nonneg fun _ _ => le_max_left _ _

theorem capped_exposure_bounds {k : ℕ} (w : Fin k → ℝ) (i : Fin k) (t : NNReal) :
    0≤exposureAtRank i t w ∧ exposureAtRank i t w≤t := by
  have ej : rankEntry w i ≤ rankFinish w i := le_add_of_nonneg_right (le_max_left _ _)
  have pos := le_min t.coe_nonneg (rank_entry_nonneg w i)
  exact ⟨sub_nonneg.mpr (min_le_min_left _ ej), (sub_le_self _ pos).trans (min_le_left _ _)⟩

theorem rank_entry_predecessor {k : ℕ} (w : Fin k → ℝ) (i : Fin k) (hi : i.val≠0) :
    let b : Fin k := ⟨i.val-1,by omega⟩
    rankEntry w i=rankFinish w b := by
  intro b
  have eq : Finset.Iio i=insert b (Finset.Iio b) := by
    ext a
    simp only [Finset.mem_Iio,Finset.mem_insert,Fin.ext_iff]
    change a.val < i.val ↔ a.val=i.val-1 ∨ a.val < i.val-1
    omega
  rw [rankEntry,eq,Finset.sum_insert (by simp)]
  exact add_comm _ _

theorem rank_entry_zero {k : ℕ} (w : Fin k → ℝ) (i : Fin k) (hi : i.val=0) : rankEntry w i=0 := by
  have empty : Finset.Iio i=∅ := by
    ext j
    simp only [Finset.mem_Iio,Finset.not_mem_empty]
    change j.val < i.val ↔ False
    rw [hi];simp
  simp [rankEntry,empty]

theorem net_at_rank_adapted {k h : ℕ} (i : Fin k) (live : i.val<h) :
    Adapted (rankCalendarFiltration k h) (netAtRank i) := by
  intro t
  let F := rankCalendarFiltration k h t
  have measured : @Measurable _ _ F (MeasurableSpace.pi : MeasurableSpace (Fin k → ℝ)) (rankCalendar h t) :=
    measurable_iff_comap_le.mpr (le_iSup₂_of_le t le_rfl le_rfl)
  have seen (b : Fin k) : Measurable[F] (fun w => rankCalendar h t w b) :=
    (measurable_pi_apply b).comp measured
  have capped (b : Fin k) (lh : b.val<h) :
      Measurable[F] (fun w => min (t:ℝ) (rankFinish w b)) := by
    have tr : (fun w => min (t:ℝ) (rankFinish w b))=(fun w => min (t:ℝ) (rankCalendar h t w b)) := by
      funext w;by_cases done : rankFinish w b≤t
      · simp [rankCalendar,lh,done]
      · simp [rankCalendar,lh,done,min_eq_left (le_of_not_ge done),min_eq_left (show (t:ℝ)≤t+1 from by linarith)]
    rw [tr];exact measurable_const.min (seen b)
  have cEntry : Measurable[F] (fun w => min (t:ℝ) (rankEntry w i)) := by
    by_cases first : i.val=0
    · simp_rw [rank_entry_zero _ _ first];exact measurable_const
    · simp_rw [rank_entry_predecessor _ _ first]
      exact capped _ (by dsimp;omega)
  have cN : Measurable[F] (countAtRank i t) := by
    have eq : countAtRank i t=(fun w => if rankCalendar h t w i≤t then (1:ℝ) else 0) := by
      funext w
      by_cases hit : rankFinish w i≤t <;> simp [countAtRank,rankCalendar,live,hit,
        show ¬(t:ℝ)+1≤t from by linarith]
    rw [eq];exact Measurable.ite (measurableSet_le (seen i) measurable_const) measurable_const measurable_const
  exact (cN.sub (measurable_const.mul ((capped i live).sub cEntry))).stronglyMeasurable

theorem net_at_rank_integrable {k h : ℕ} (i : Fin k) (live : i.val<h) (t : NNReal)
    (Q : Measure (Fin k → ℝ)) [IsFiniteMeasure Q] : Integrable (netAtRank i t) Q := by
  have sm : AEStronglyMeasurable (netAtRank i t) Q := ((net_at_rank_adapted i live t).mono ((rankCalendarFiltration k h).le t)).aestronglyMeasurable
  apply (integrable_const (1+((otherPartners i:ℝ)+1)*t)).mono' sm
  filter_upwards with w
  have price := capped_exposure_bounds w i t
  have no : |countAtRank i t w|≤1 := by unfold countAtRank;split <;> norm_num
  have rt : 0≤(otherPartners i:ℝ)+1 := by positivity
  change |countAtRank i t w-((otherPartners i:ℝ)+1)*exposureAtRank i t w|≤_
  calc _ ≤ |countAtRank i t w|+|((otherPartners i:ℝ)+1)*exposureAtRank i t w| := abs_sub _ _
       _ ≤ _ := by rw [abs_of_nonneg (mul_nonneg rt price.1)];exact add_le_add no (mul_le_mul_of_nonneg_left price.2 rt)
end GTAll.Clocks
