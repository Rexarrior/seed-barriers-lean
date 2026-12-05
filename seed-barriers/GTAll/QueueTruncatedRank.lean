import GTAll.QueueExactRankCap
import GTAll.QueueWordResidual
import Mathlib.MeasureTheory.Integral.Bochner.Set

namespace GTAll.Quenched
open MeasureTheory Set

/-- Charge overflow of the terminal rank once in the truncated queue
expectation. The moment of the nonnegative upper bound is taken on the
entire original sample, including the discarded event. -/
theorem truncated_rank_expectation {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (bad : Set Ω) (mb : MeasurableSet bad) (X Y : Ω → ℝ) {w : ℝ} (wp : 0<w)
    (xn : ∀ x,0≤X x) (yn : ∀ x,0≤Y x) (iy : Integrable Y μ) (pay : ∀ x∉bad,X x≤Y x) :
    (∫ x,min 1 (X x/w) ∂μ)≤μ.real bad+(∫ x,Y x ∂μ)/w := by
  have ib : Integrable (bad.indicator (fun _ : Ω => (1:ℝ))) μ := (integrable_const 1).indicator mb
  have upper : (∫ x,min 1 (X x/w) ∂μ)≤∫ x,bad.indicator (fun _ : Ω => (1:ℝ)) x+Y x/w ∂μ := by
    apply integral_mono_of_nonneg (.of_forall (fun x => le_min zero_le_one (div_nonneg (xn x) wp.le))) (ib.add (iy.div_const w))
    apply Filter.Eventually.of_forall
    intro x
    change min 1 (X x/w)≤bad.indicator (fun _ : Ω => (1:ℝ)) x+Y x/w
    by_cases hx : x∈bad
    · rw [indicator_of_mem hx]
      exact (min_le_left _ _).trans (le_add_of_nonneg_right (div_nonneg (yn x) wp.le))
    · rw [indicator_of_not_mem hx,zero_add]
      exact (min_le_right _ _).trans (div_le_div_of_nonneg_right (pay x hx) wp.le)
  rw [integral_add ib (iy.div_const w),integral_indicator mb,setIntegral_const,smul_eq_mul,mul_one,
    integral_div] at upper
  exact upper

end GTAll.Quenched
