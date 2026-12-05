import GTAll.EarlyQueueRates
import GTAll.ConditionalProfileRates

namespace GTAll.Quenched
open Real

/-- Normalization of the largest early queue costs by the actual quenched
window width with q₂ allowed to vary. These are the first three terms of
eq:qc-sup before adding the constant and the cap failure. -/
theorem normalized_queue_costs {n q d : ℝ} (np : 0<n) (qp : 0<q) (q1 : q≤1) (dp : 0<d) :
    let w := sqrt (n/(q*d^3))
    (sqrt n/d^2)/w≤sqrt (d⁻¹) ∧ (n/d^6)/w≤sqrt (n/d^9) ∧ d/w≤sqrt (d^5/n) := by
  let w := sqrt (n/(q*d^3))
  have wp : 0<w := sqrt_pos.mpr (by positivity)
  have w₂ : w^2=n/(q*d^3) := sq_sqrt (by positivity)
  have first : ((sqrt n/d^2)/w)^2=q/d := by
    rw [div_pow,div_pow,sq_sqrt np.le,w₂]
    field_simp
    ring
  have second : ((n/d^6)/w)^2=q*(n/d^9) := by
    rw [div_pow,w₂]
    field_simp
    ring
  have third : (d/w)^2=q*(d^5/n) := by
    rw [div_pow,w₂]
    field_simp
    ring
  refine ⟨?_,?_,?_⟩
  · apply (le_sqrt (by positivity) (inv_nonneg.mpr dp.le)).mpr
    rw [first,←one_div]
    exact div_le_div_of_nonneg_right q1 dp.le
  · apply (le_sqrt (by positivity) (by positivity)).mpr
    rw [second]
    exact mul_le_of_le_one_left (by positivity) q1
  · apply (le_sqrt (by positivity) (by positivity)).mpr
    rw [third]
    exact mul_le_of_le_one_left (by positivity) q1

end GTAll.Quenched
