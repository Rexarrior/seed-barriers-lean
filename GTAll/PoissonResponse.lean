import GTAll.PoissonSeries
import Mathlib.Probability.ProbabilityMassFunction.Integrals

namespace GTAll.ERCenter

open MeasureTheory ProbabilityTheory GTAll.Rows
open scoped NNReal

/-- The analytic continuation equals expectation under the actual Poisson law on ℕ. -/
theorem response_integral {g : ℕ → ℝ} {C : ℝ} (hg : ∀ k,|g k|≤C) (x : ℝ≥0) :
    response g x=∫ k,g k ∂poissonMeasure x := by
  have hint : Integrable g (poissonMeasure x) := (integrable_const C).mono'
    (measurable_of_countable g).aestronglyMeasurable (Filter.Eventually.of_forall hg)
  rw [response_poisson,poissonMeasure,PMF.integral_eq_tsum _ _ hint]
  congr 1; funext k
  change _ = (ENNReal.ofReal (poissonPMFReal x k)).toReal*g k
  rw [ENNReal.toReal_ofReal poissonPMFReal_nonneg]

theorem response_range {g : ℕ → ℝ} {a b x : ℝ} (lo : ∀ k,a≤g k) (hi : ∀ k,g k≤b) (hx : 0≤x) :
    response g x ∈ Set.Icc a b := by
  let q : ℝ≥0 := ⟨x,hx⟩
  have hg (k : ℕ) : |g k|≤max |a| |b| :=
    abs_le.mpr ⟨by linarith [lo k,neg_abs_le a,le_max_left |a| |b|],
      (hi k).trans ((le_abs_self b).trans (le_max_right _ _))⟩
  have hint : Integrable g (poissonMeasure q) := (integrable_const (max |a| |b|)).mono'
    (measurable_of_countable g).aestronglyMeasurable (Filter.Eventually.of_forall hg)
  rw [show response g x=∫ k,g k ∂poissonMeasure q from response_integral hg q]
  constructor
  · simpa using integral_mono (integrable_const a) hint lo
  · simpa using integral_mono hint (integrable_const b) hi

theorem response_iterated {g : ℕ → ℝ} {C : ℝ} (hg : ∀ k,|g k|≤C) (d : ℝ) (j : ℕ) :
    iteratedDeriv j (fun z => response g (d*z))=fun z => d^j*response (delta^[j] g) (d*z) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ,ih]
    funext z
    have df := response_deriv (GTAll.Prescribed.abs_delta hg j) (d*z)
    have h := ((df.comp z ((hasDerivAt_id z).const_mul d)).const_mul (d^j)).deriv
    convert h using 1
    simp [Function.iterate_succ_apply',pow_succ]; ring

theorem response_smooth {g : ℕ → ℝ} {C : ℝ} (hg : ∀ k,|g k|≤C) (d : ℝ) (n : ℕ) :
    ContDiff ℝ n (fun z => response g (d*z)) := by
  have diff (j : ℕ) : Differentiable ℝ (iteratedDeriv j (fun z => response g (d*z))) := by
    rw [response_iterated hg]
    exact fun z => (((response_deriv (GTAll.Prescribed.abs_delta hg j) (d*z)).comp z
      ((hasDerivAt_id z).const_mul d)).const_mul _).differentiableAt
  exact contDiff_nat_iff_iteratedDeriv.mpr ⟨fun j _ => (diff j).continuous,fun j _ => diff j⟩

theorem response_derivative_bound {g : ℕ → ℝ} {C d z : ℝ} (hg : ∀ k,|g k|≤C)
    (hd : 0≤d) (hz : 0≤z) (j : ℕ) :
    |iteratedDeriv j (fun y => response g (d*y)) z|≤d^j*(2^j*C) := by
  have hg' := GTAll.Prescribed.abs_delta hg j
  have h := response_range (fun k => (abs_le.mp (hg' k)).1) (fun k => (abs_le.mp (hg' k)).2) (mul_nonneg hd hz)
  rw [response_iterated hg,abs_mul,abs_of_nonneg (pow_nonneg hd j)]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr h) (pow_nonneg hd j)

theorem response_jet_zero {g : ℕ → ℝ} {C : ℝ} (hg : ∀ k,|g k|≤C) (d : ℝ) (j : ℕ) :
    iteratedDeriv j (fun z => response g (d*z)) 0=d^j*(delta^[j] g) 0 := by
  simp [response_iterated hg,response_zero]

end GTAll.ERCenter
