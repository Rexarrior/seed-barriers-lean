import GTAll.PhysicalSingleClockQuadratic
namespace GTAll.Clocks
open scoped NNReal
open Set MeasureTheory intervalIntegral

/-- The square compensation of a single physical gap is continuous, increasing
and adapted. Its paths start at zero and stop increasing at the observed ring. -/
theorem stopped_single_bracket_paths (m : ℕ) (j : ℝ → ℝ) (cj : Continuous j) :
    let rate := (m:ℝ)+1
    let V (u : ℝ) := ∫ v in (0:ℝ)..u,rate*(j v)^2
    let B := fun (t : ℝ≥0) (x : ℝ) => V (min (t:ℝ) (max 0 x))
    Adapted survivingClockFiltration B ∧
      ∀ x,B 0 x=0 ∧ Continuous (fun t => B t x) ∧ Monotone (fun t => B t x) := by
  intro rate V B
  have cv : Continuous (fun x => rate*(j x)^2) := continuous_const.mul (cj.pow 2)
  have cV : Continuous V := continuous_iff_continuousAt.mpr fun x =>
    (integral_hasDerivAt_right (cv.intervalIntegrable 0 x)
      cv.aestronglyMeasurable.stronglyMeasurableAtFilter cv.continuousAt).continuousAt
  have mv : Monotone V := by
    intro s t st
    have add := integral_add_adjacent_intervals (μ:=volume) (cv.intervalIntegrable (0:ℝ) s) (cv.intervalIntegrable s t)
    have pos := integral_nonneg_of_forall (μ:=volume) st (fun v => mul_nonneg (show 0≤rate by dsimp [rate]; positivity) (sq_nonneg (j v)))
    dsimp only [V];linarith
  have eq : B=(fun (t : ℝ≥0) x => censoredValue V V t x) := by
    funext t x
    by_cases hit : x≤(t:ℝ)
    · simp [B,censoredValue,hit,min_eq_right (max_le t.coe_nonneg hit)]
    · have late : (t:ℝ)≤max 0 x := (lt_of_not_ge hit).le.trans (le_max_right _ _)
      simp [B,censoredValue,hit,min_eq_left late]
  refine ⟨?_,?_⟩
  · rw [eq]; exact censoredValue_adapted V V cV
  · intro x
    refine ⟨?_,cV.comp (NNReal.continuous_coe.min continuous_const),?_⟩
    · simp [B,V,min_eq_left (le_max_left (0:ℝ) x)]
    · intro s t st;exact mv (min_le_min (show (s:ℝ)≤t from st) le_rfl)
end GTAll.Clocks
