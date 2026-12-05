import GTAll.PhysicalRankCountAdapted
namespace GTAll.Clocks
open MeasureTheory Set

noncomputable def clippedEntry {k : ℕ} (i : Fin k) (t : NNReal) (w : Fin k → ℝ) := min (t:ℝ) (rankEntry w i)
noncomputable def clippedFinish {k : ℕ} (i : Fin k) (t : NNReal) (w : Fin k → ℝ) := min (t:ℝ) (rankFinish w i)

theorem physical_rank_observables {k h : ℕ} (i : Fin k) (live : i.val<h) (t : NNReal) :
    let F := rankCalendarFiltration k h t
    Measurable[F] (clippedEntry i t) ∧ Measurable[F] (clippedFinish i t) ∧ Measurable[F] (countAtRank i t) := by
  intro F
  have measured : @Measurable _ _ F (MeasurableSpace.pi : MeasurableSpace (Fin k → ℝ)) (rankCalendar h t) :=
    measurable_iff_comap_le.mpr (le_iSup₂_of_le t le_rfl le_rfl)
  have seen (b : Fin k) : Measurable[F] (fun w => rankCalendar h t w b) := (measurable_pi_apply b).comp measured
  have cap (b : Fin k) (ok : b.val<h) : Measurable[F] (clippedFinish b t) := by
    have eq : clippedFinish b t=(fun w => min (t:ℝ) (rankCalendar h t w b)) := by
      funext w
      by_cases hit : rankFinish w b≤t
      · simp [clippedFinish,rankCalendar,ok,hit]
      · simp [clippedFinish,rankCalendar,ok,hit,min_eq_left (le_of_not_ge hit),min_eq_left (show (t:ℝ)≤t+1 from by linarith)]
    rw [eq];exact measurable_const.min (seen b)
  refine ⟨?_,cap i live,?_⟩
  · change Measurable[F] (fun w => min (t:ℝ) (rankEntry w i))
    by_cases first : i.val=0
    · simp_rw [rank_entry_zero _ _ first];exact measurable_const
    · simp_rw [rank_entry_predecessor _ _ first]
      exact cap _ (by dsimp;omega)
  · have eq : countAtRank i t=(fun w => if rankCalendar h t w i≤t then (1:ℝ) else 0) := by
      funext w
      by_cases hit : rankFinish w i≤t <;> simp [countAtRank,rankCalendar,live,hit,show ¬(t:ℝ)+1≤t from by linarith]
    rw [eq];exact Measurable.ite (measurableSet_le (seen i) measurable_const) measurable_const measurable_const

noncomputable def weightedAtRank {k : ℕ} (g F : ℝ → ℝ) (i : Fin k) (t : NNReal) (w : Fin k → ℝ) :=
  countAtRank i t w*g (clippedFinish i t w)-
    ((otherPartners i:ℝ)+1)*(F (clippedFinish i t w)-F (clippedEntry i t w))

theorem weighted_at_rank_adapted {k h : ℕ} (i : Fin k) (live : i.val<h) {g F : ℝ → ℝ}
    (cg : Continuous g) (cf : Continuous F) :
    Adapted (rankCalendarFiltration k h) (weightedAtRank g F i) := by
  intro t
  obtain ⟨start,last,hit⟩ := physical_rank_observables i live t
  exact ((hit.mul (cg.measurable.comp last)).sub
    (measurable_const.mul ((cf.measurable.comp last).sub (cf.measurable.comp start)))).stronglyMeasurable

theorem weighted_rank_uniform_bound {k : ℕ} (i : Fin k) (t : NNReal) {g F : ℝ → ℝ}
    (cg : Continuous g) (cf : Continuous F) : ∃ B : ℝ,∀ w,|weightedAtRank g F i t w|≤B := by
  obtain ⟨G,bg⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=(t:ℝ))).exists_bound_of_continuousOn cg.continuousOn
  obtain ⟨C,bc⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=(t:ℝ))).exists_bound_of_continuousOn cf.continuousOn
  let rate := (otherPartners i:ℝ)+1
  have rp : 0≤rate := by dsimp [rate];positivity
  refine ⟨G+rate*(C+C),?_⟩
  intro w
  have hi : clippedEntry i t w∈Icc (0:ℝ) t := ⟨le_min t.coe_nonneg (rank_entry_nonneg w i),min_le_left _ _⟩
  have fin : 0≤rankFinish w i := add_nonneg (rank_entry_nonneg w i) (le_max_left _ _)
  have hj : clippedFinish i t w∈Icc (0:ℝ) t := ⟨le_min t.coe_nonneg fin,min_le_left _ _⟩
  have hit : |countAtRank i t w|≤1 := by unfold countAtRank;split <;> norm_num
  unfold weightedAtRank
  apply (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul];exact (mul_le_mul_of_nonneg_right hit (abs_nonneg _)).trans ((one_mul _).le.trans (bg _ hj))
  · rw [abs_mul,abs_of_nonneg rp]; exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (bc _ hj) (bc _ hi))) rp

theorem weighted_at_rank_integrable {k h : ℕ} (i : Fin k) (live : i.val<h) (t : NNReal) {g F : ℝ → ℝ}
    (cg : Continuous g) (cf : Continuous F) (Q : Measure (Fin k → ℝ)) [IsFiniteMeasure Q] :
    Integrable (weightedAtRank g F i t) Q := by
  obtain ⟨B,bound⟩ := weighted_rank_uniform_bound i t cg cf
  exact (integrable_const B).mono' (((weighted_at_rank_adapted i live cg cf t).mono
    ((rankCalendarFiltration k h).le t)).aestronglyMeasurable) (.of_forall bound)
end GTAll.Clocks
