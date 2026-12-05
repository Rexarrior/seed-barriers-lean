import GTAll.CubicBandScale

namespace GTAll.CubicPassage
open Filter
set_option autoImplicit false

/-- All integer-rank mesh errors and the small correction to the leading height
    are absorbed uniformly, for populations above d^5. -/
theorem eventual_rank_scales {γ c M T m ε : ℝ} (gp : 0<γ) (cp : 0<c) (tp : 0<T) (mp : 0<m) (ep : 0<ε) :
    ∀ᶠ d : ℝ in atTop,1≤d ∧ M/d≤γ*c/4 ∧ ∀ (n : ℕ),d^5≤(n:ℝ) →
      1+T<(γ*c/16)*n/d^3 ∧ d^3≤(m/2)*n*T^2 ∧ 6≤ε*((n:ℝ)/d) := by
  let r := γ*c/16
  have rp : 0<r := by dsimp [r]; positivity
  have vp : 0<(m/2)*T^2 := by positivity
  have up : 0<γ*c/4 := by positivity
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (M/(γ*c/4)),
    eventually_ge_atTop ((2+T)/r),eventually_ge_atTop (1/((m/2)*T^2)),eventually_ge_atTop (6/ε)] with d d1 mc large med late
  have dp : 0<d := by linarith
  refine ⟨d1,(div_le_iff₀ dp).mpr (by linarith only [(div_le_iff₀ up).mp mc,mul_comm d (γ*c/4)]),?_⟩
  intro n hi
  have d4 := (pow_le_pow_right₀ d1 (show 4≤5 by decide)).trans hi
  have d2 := (pow_le_pow_right₀ d1 (show 2≤5 by decide)).trans hi
  have sc : d≤(n:ℝ)/d^3 := (le_div_iff₀ (pow_pos dp 3)).mpr (by nlinarith only [d4])
  have rd := (div_le_iff₀ rp).mp large
  have md := (div_le_iff₀ vp).mp med
  have ld := (div_le_iff₀ ep).mp late
  refine ⟨?_,?_,?_⟩
  · have h := mul_le_mul_of_nonneg_left sc rp.le
    change 1+T<r*n/d^3
    nlinarith only [rd,h,show r*(n/d^3)=r*n/d^3 by ring]
  · have h : d^3≤((m/2)*T^2)*d^4 := by nlinarith only [mul_le_mul_of_nonneg_right md (pow_nonneg dp.le 3)]
    nlinarith only [h,mul_le_mul_of_nonneg_left d4 vp.le]
  · have h : d≤(n:ℝ)/d := (le_div_iff₀ dp).mpr (by nlinarith only [d2])
    nlinarith only [ld,mul_le_mul_of_nonneg_left h ep.le]
end GTAll.CubicPassage
