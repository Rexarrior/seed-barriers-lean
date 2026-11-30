import GTAll.PhysicalIsolatedGapTest
import GTAll.PhysicalHistorySurvivalAtom
namespace GTAll.Clocks
open MeasureTheory Set Finset GTAll.ClockQueue

noncomputable def rankEntry {k : ℕ} (w : Fin k → ℝ) (i : Fin k) : ℝ :=
  ∑ b ∈ Finset.Iio i,max 0 (w b)

noncomputable def rankFinish {k : ℕ} (w : Fin k → ℝ) (i : Fin k) := rankEntry w i+max 0 (w i)

theorem rank_finish_le_entry {k : ℕ} (w : Fin k → ℝ) {i j : Fin k} (lt : i<j) :
    rankFinish w i ≤ rankEntry w j := by
  have subi : insert i (Finset.Iio i) ⊆ Finset.Iio j := by
    intro b hb
    rcases mem_insert.mp hb with rfl|h
    · exact Finset.mem_Iio.mpr lt
    · exact Finset.mem_Iio.mpr ((Finset.mem_Iio.mp h).trans lt)
  have bound := sum_le_sum_of_subset_of_nonneg (f:=fun b => max (0:ℝ) (w b)) subi
    (fun _ _ _ => le_max_left _ _)
  rw [Finset.sum_insert (by simp)] at bound
  simpa only [rankFinish,rankEntry,add_comm] using bound

theorem measurable_rank_entry {k : ℕ} (i : Fin k) : Measurable (fun w : Fin k → ℝ => rankEntry w i) :=
  Finset.measurable_sum _ (fun a _ => measurable_const.max (measurable_pi_apply a))

noncomputable def rankCalendar {k : ℕ} (h : ℕ) (t : NNReal) (w : Fin k → ℝ) (i : Fin k) : ℝ :=
  if i.val<h ∧ rankFinish w i≤t then rankFinish w i else (t:ℝ)+1

theorem measurable_rank_calendar {k : ℕ} (h : ℕ) (t : NNReal) :
    Measurable (rankCalendar (k:=k) h t) := by
  apply measurable_pi_lambda
  intro i
  have mf : Measurable (fun w : Fin k → ℝ => rankFinish w i) :=
    (measurable_rank_entry i).add (measurable_const.max (measurable_pi_apply i))
  by_cases isLive : i.val<h
  · simp only [rankCalendar,isLive,true_and]
    exact Measurable.ite (measurableSet_le mf measurable_const) mf measurable_const
  · simp [rankCalendar,isLive]

noncomputable def rankCalendarFiltration (k h : ℕ) :=
  Filtration.natural (rankCalendar (k:=k) h) (fun t => (measurable_rank_calendar h t).stronglyMeasurable)

noncomputable def gapAge {k : ℕ} (i : Fin (k+1)) (t : NNReal) (y : Fin k → ℝ) : NNReal :=
  ((t:ℝ)-rankEntry ((isolatedGap i).symm (y,0)) i).toNNReal

private theorem refill {k : ℕ} (i : Fin (k+1)) (y : Fin k → ℝ) (x : ℝ) :
    (isolatedGap i).symm (y,x)=i.insertNth x y := by
  rfl

private theorem same_off_coordinate {k : ℕ} (i : Fin (k+1)) (y : Fin k → ℝ) (x z : ℝ)
    (b : Fin (k+1)) (ne : b≠i) :
    (isolatedGap i).symm (y,x) b=(isolatedGap i).symm (y,z) b := by
  obtain ⟨j,rfl⟩ := (Fin.exists_succAbove_eq_iff.mpr ne)
  simp [refill]

theorem rank_entry_frozen {k : ℕ} (i : Fin (k+1)) (y : Fin k → ℝ) (x z : ℝ)
    (j : Fin (k+1)) (le : j ≤ i) :
    rankEntry ((isolatedGap i).symm (y,x)) j=rankEntry ((isolatedGap i).symm (y,z)) j := by
  apply Finset.sum_congr rfl
  intro b hb
  rw [same_off_coordinate i y x z b ((Finset.mem_Iio.mp hb).trans_le le).ne]

theorem rank_calendar_past_surviving {k : ℕ} (h : ℕ) (i : Fin (k+1)) (s : NNReal)
    {E : Set (Fin (k+1) → ℝ)} (past : MeasurableSet[rankCalendarFiltration (k+1) h s] E) :
    ∀ y,∀ x>(gapAge i s y:ℝ),∀ z>(gapAge i s y:ℝ),
      (isolatedGap i).symm (y,x)∈E ↔ (isolatedGap i).symm (y,z)∈E := by
  intro y x hx z hz
  apply natural_observation_events _ _ s _ _ _ past
  intro t ts
  funext j
  by_cases early : j < i
  · have same : rankFinish ((isolatedGap i).symm (y,x)) j=rankFinish ((isolatedGap i).symm (y,z)) j := by
      unfold rankFinish
      rw [rank_entry_frozen i y x z j early.le,same_off_coordinate i y x z j early.ne]
    simp only [rankCalendar,same]
  · have after (a : ℝ) (ha : (gapAge i s y:ℝ)<a) :
        (t:ℝ)<rankFinish ((isolatedGap i).symm (y,a)) j := by
      let w := (isolatedGap i).symm (y,a)
      have bound : (s:ℝ)-rankEntry ((isolatedGap i).symm (y,0)) i ≤ (gapAge i s y:ℝ) :=
        Real.le_coe_toNNReal _
      have ei : rankEntry w i=rankEntry ((isolatedGap i).symm (y,0)) i := rank_entry_frozen i y a 0 i le_rfl
      have ti : (t:ℝ)<rankFinish w i := by
        have wv : w i=a := by simp [w,refill]
        rw [rankFinish,ei,wv]
        linarith [le_max_right (0:ℝ) a,show (t:ℝ)≤s from ts]
      rcases (le_of_not_gt early).eq_or_lt with eq|lt
      · exact ti.trans_le (congrArg (rankFinish w) eq).le
      · exact ti.trans_le ((rank_finish_le_entry w lt).trans (le_add_of_nonneg_right (le_max_left _ _)))
    simp [rankCalendar,not_le_of_gt (after x hx),not_le_of_gt (after z hz)]
end GTAll.Clocks
