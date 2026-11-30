import GTAll.DeadlineRankBudgets
import GTAll.DeadlineUniformGrowth

namespace GTAll.Quenched

/-- The sample-size, mean-profile and seed-count tolerances entering the actual
Bernstein estimate follow from the individual seed mask and the center's zero.
The first conclusion pays for deletion of seeded two-hit targets. -/
theorem deadline_sample_scales {L M s γ t H F k S d ℓ C g : ℝ}
    (center : RetainedCenter L M s γ t H k F) (Mn : 0≤M) (Lp : 1/2≤L)
    (Hp : 0<H) (d1 : 1≤d) (l1 : 1≤ℓ) (C1 : 1≤C) (gn : 0≤g) (γmax : γ≤g)
    (mask : |S-k|≤(H/ℓ^5)/C) :
    let A := H/ℓ^5
    S≤3*H ∧ 2*(A/C)≤2*A ∧ d*(A/C)+γ*(A/C)≤(1+g)*d*A ∧
      d*(A/C)+(d*A/C+γ*(A/C))≤(2+g)*d*A := by
  let A := H/ℓ^5
  have lp : 0<ℓ := zero_lt_one.trans_le l1
  have Cp := zero_lt_one.trans_le C1
  have Ap : 0<A := div_pos Hp (pow_pos lp 5)
  have ac : A/C≤A := div_le_self Ap.le C1
  have aH : A≤H := div_le_self Hp.le (one_le_pow₀ l1)
  have z := center.2.2.1
  change L*k+M*(retainedMass s (γ*k) t F)^2/2-F=0 at z
  have kH : k≤2*H := by
    linarith only [z,mul_nonneg Mn (sq_nonneg (retainedMass s (γ*k) t F)),center.2.1.2,mul_le_mul_of_nonneg_right Lp center.1]
  have AS := (abs_le.mp mask).2
  change S-k≤A/C at AS
  have smax := ac.trans aH
  have dn := zero_lt_one.trans_le d1
  have ga : γ*(A/C)≤g*(d*A) := by
    exact mul_le_mul γmax (ac.trans (le_mul_of_one_le_left Ap.le d1)) (div_pos Ap Cp).le gn
  have da := mul_le_mul_of_nonneg_left ac dn.le
  dsimp only
  change S≤3*H ∧ 2*(A/C)≤2*A ∧ d*(A/C)+γ*(A/C)≤(1+g)*d*A ∧
    d*(A/C)+(d*A/C+γ*(A/C))≤(2+g)*d*A
  rw [show d*A/C=d*(A/C) by ring]
  exact ⟨by linarith only [AS,smax,kH],by linarith only [ac],by linarith only [ga,da],by linarith only [ga,da]⟩

end GTAll.Quenched
