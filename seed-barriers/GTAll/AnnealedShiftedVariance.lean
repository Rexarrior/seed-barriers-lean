import GTAll.ERCenterTheorem
import GTAll.DeadlineStationaryCurve

namespace GTAll.ERCenter
open Real Filter Topology

/-- Relate the variance at the manuscript's shifted integer seed budget to
the exact rounded reference variance. The displayed error is charged only
to the shift in the number of nonseed rows. -/
theorem shifted_variance_identity {n d q s c a k Q : ℝ} (np : 0<n)
    (sp : 0<s) (cp : 0<c) (Q1 : Q<1) :
    let w₂ := n/(q*d^3)
    (n-k)*Q*(1-Q)/w₂ =
      (((n-a)*Q/(1-Q))/(n*(c/(s*d^3))))*(c*q/s)*(1-Q)^2+
        (a-k)*Q*(1-Q)/w₂ := by
  dsimp only
  have gap := (sub_pos.mpr Q1).ne'
  field_simp
  ring

/-- With nonnegative Bernoulli parameter, moving a budget by a bounded
number of standard deviations contributes a vanishing normalized variance
error. This is uniform over the threshold crossing probabilities. -/
theorem shifted_variance_error {w k a Q : ℝ} (wp : 0<w) (Q0 : 0≤Q) (Q1 : Q≤1) (x : ℝ)
    (shift : |a-k|≤|x| * w+2) :
    |(a-k)*Q*(1-Q)/w^2|≤(|x|+2/w)/w := by
  have g : 0≤1-Q := sub_nonneg.mpr Q1
  have g1 : 1-Q≤1 := sub_le_self _ Q0
  rw [abs_div,abs_mul,abs_mul,abs_of_nonneg Q0,abs_of_nonneg g,abs_of_nonneg (sq_nonneg w)]
  apply (div_le_div_of_nonneg_right (((mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) Q0) g1).trans
    (mul_le_of_le_one_right (abs_nonneg _) Q1)).trans shift) (sq_nonneg _)).trans_eq
  field_simp [wp.ne']
  ring_nf
  simp

end GTAll.ERCenter
