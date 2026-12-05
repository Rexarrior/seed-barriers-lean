import GTAll.ClockErrLimit

namespace GTAll.CubicPassage
open Filter GTAll.ClockMargins
open scoped Topology
set_option autoImplicit false

theorem conditioned_cubic_cost {d : ℕ → ℝ} (growth : Tendsto d atTop atTop)
    (sparse : Tendsto (fun n : ℕ => d n^7/(n:ℝ)) atTop (𝓝 0)) (p A c : ℝ) (cp : 0<c) (Ap : 0≤A) :
    Tendsto (fun n : ℕ => Real.exp (p*d n^2)*(A*(1+d n^2)*(1+Real.log (d n))*Real.exp (-c*(n/d n^4)))) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => Real.exp (p*d n^2)*Real.exp (-c*(n/d n^2))) atTop (𝓝 0) := by
  have late := growth.eventually (eventually_ge_atTop (1:ℝ))
  have nonneg (n : ℕ) (h : 1≤d n) := Real.log_nonneg h
  have cmp (n k : ℕ) (h : 1≤d n) (hk : k≤5) :
      Real.exp (-c*(n/d n^k))≤Real.exp (-c*(n/d n^5)) := by
    have dp : 0<d n := by linarith
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos dp k) (pow_le_pow_right₀ h hk)) (neg_nonpos.mpr cp.le))
  constructor
  · apply squeeze_zero' _ _ (passage_cost_tends_zero growth sparse p A c cp Ap)
    · filter_upwards [late] with n h
      have lp := nonneg n h
      positivity
    filter_upwards [late] with n h
    have lp := nonneg n h
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (cmp n 4 h (by decide)) (by positivity)) (Real.exp_pos _).le
  · apply squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) _ (passage_cost_tends_zero growth sparse p 1 c cp zero_le_one)
    filter_upwards [late] with n h
    have coeff : 1≤1*(1+d n^2)*(1+Real.log (d n)) := one_le_mul_of_one_le_of_one_le (by nlinarith only [sq_nonneg (d n)]) (by linarith only [nonneg n h])
    exact mul_le_mul_of_nonneg_left ((cmp n 2 h (by decide)).trans (le_mul_of_one_le_left (Real.exp_pos _).le coeff)) (Real.exp_pos _).le
end GTAll.CubicPassage
