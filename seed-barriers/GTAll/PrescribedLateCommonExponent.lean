import GTAll.PrescribedWindowLateStopPrice

namespace GTAll.ClockMargins
open Real
set_option maxHeartbeats 500000

/-- An interval can be much farther from the origin than h₀. Its
three exponents still pay the smallest scale n K² h₀³. In particular
the condition d²h₀ ≤ 1 is imposed only at the starting scale. -/
theorem late_three_exponents {n d K a h₀ h C : ℝ} (np : 0<n) (dp : 0<d) (Kp : 0<K)
    (ap : 0<a) (start : 0<h₀) (later : h₀≤h) (small : d^2*h₀≤1)
    (seed : a≤n*h) (control : 1≤C) (degree : K≤C*d^2) :
    let V := n*K^2*h^3/(1+d^2*h)
    let A := n^2*K^2*h^4/a
    let W := n*d*K^2*h^3/(1+K*h)
    n*K^2*h₀^3/2≤V ∧ V≤A ∧ d/C*V≤W := by
  intro V A W
  have hp := start.trans_le later
  have Cp := zero_lt_one.trans_le control
  have vden : 0<1+d^2*h := by positivity
  have wden : 0<1+K*h := by positivity
  have monotone : h₀^3*(1+d^2*h)≤h^3*(1+d^2*h₀) := by
    have four := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ start.le later 2)
      (show 0≤d^2*h*h₀ by positivity)
    nlinarith only [four,pow_le_pow_left₀ start.le later 3]
  have hscale : h₀^3*(1+d^2*h)≤h^3*2 := monotone.trans (mul_le_mul_of_nonneg_left
    (by linarith only [small] : 1+d^2*h₀≤2) (pow_nonneg hp.le 3))
  have aPay : V≤n*K^2*h^3 := div_le_self (by positivity) (by nlinarith only [mul_nonneg (sq_nonneg d) hp.le])
  refine ⟨?_,aPay.trans ?_,?_⟩
  · apply (div_le_div_iff₀ (by norm_num : (0:ℝ)<2) vden).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hscale (show 0≤n*K^2 by positivity)]
  · apply (le_div_iff₀ ap).mpr
    nlinarith only [mul_le_mul_of_nonneg_left seed (show 0≤n*K^2*h^3 by positivity)]
  · have dd : 1+K*h≤C*(1+d^2*h) := by
      nlinarith only [control,mul_le_mul_of_nonneg_right degree hp.le]
    dsimp only [V,W]
    rw [div_mul_div_comm]
    apply (div_le_div_iff₀ (mul_pos Cp vden) wden).mpr
    nlinarith only [mul_le_mul_of_nonneg_left dd (show 0≤d*(n*K^2*h^3) by positivity)]

end GTAll.ClockMargins
