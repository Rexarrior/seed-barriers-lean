import GTAll.RaceTrace

namespace GTAll.Clocks

open MeasureTheory ProbabilityTheory Set

noncomputable def firstGap {m : ℕ} (r : Fin (m+2)) (j : Fin (m+1)) (w : Fin (m+2) → ℝ) := w (r.succAbove j)

noncomputable def remainingGaps {m : ℕ} (r : Fin (m+2)) (j : Fin (m+1)) (w : Fin (m+2) → ℝ) (i : Fin m) :=
  w (r.succAbove (j.succAbove i))-firstGap r j w

noncomputable def winnerCell {m : ℕ} (r : Fin (m+2)) (j : Fin (m+1)) :=
  {w : Fin (m+2) → ℝ | ∀ i : Fin m,firstGap r j w<w (r.succAbove (j.succAbove i))}

noncomputable def winnerTime (m : ℕ) (A : Set ℝ) :=
  ENNReal.ofReal (((m:ℝ)+1)⁻¹) • (expMeasure ((m:ℝ)+1)).restrict A

instance (m : ℕ) (A : Set ℝ) : IsFiniteMeasure (winnerTime m A) := by
  haveI : IsProbabilityMeasure (expMeasure ((m:ℝ)+1)) := isProbabilityMeasureExponential (by positivity)
  constructor; simp [winnerTime,Measure.smul_apply,smul_eq_mul]; finiteness

theorem measurable_transition {m : ℕ} (r : Fin (m+2)) (j : Fin (m+1)) :
    Measurable (fun w => (firstGap r j w,remainingGaps r j w)) :=
  (measurable_pi_apply _).prodMk (measurable_pi_lambda _ fun i => (measurable_pi_apply (r.succAbove (j.succAbove i))).sub (measurable_pi_apply (r.succAbove j)))

/-- Measure identity for arbitrary correlated observations of both time and residuals,
    including an external selection by any measurable function of the gap. -/
theorem reserve_transition_law {m : ℕ} (r : Fin (m+2)) (j : Fin (m+1)) (A : Set ℝ) (ha : MeasurableSet A) :
    ((clockProduct (m+2)).restrict (winnerCell r j ∩ (firstGap r j) ⁻¹' A)).map
      (fun w => (firstGap r j w,remainingGaps r j w))=(winnerTime m A).prod (clockProduct m) := by
  symm
  apply Measure.prod_eq
  intro T B hT hB
  rw [Measure.map_apply (measurable_transition r j) (hT.prod hB),Measure.restrict_apply ((measurable_transition r j) (hT.prod hB))]
  have eq : (fun w => (firstGap r j w,remainingGaps r j w)) ⁻¹' (T ×ˢ B) ∩
      (winnerCell r j ∩ (firstGap r j) ⁻¹' A)=
      {w : Fin (m+2) → ℝ | let t := w (r.succAbove j)
        t∈T∩A ∧ (∀ i,t<w (r.succAbove (j.succAbove i))) ∧ (fun i => w (r.succAbove (j.succAbove i))-t)∈B} := by
    ext w; simp [firstGap,remainingGaps,winnerCell,Set.mem_prod, and_comm,and_left_comm,and_assoc]; intros; rfl
  rw [eq,reserve_then_race m r j (T∩A) B (hT.inter ha) hB]
  simp [winnerTime,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply hT]

end GTAll.Clocks
