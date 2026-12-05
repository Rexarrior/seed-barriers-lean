import GTAll.InitialSimplicity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace GTAll.ClockMargins
open Filter
open scoped Topology
set_option autoImplicit false

/-- The prescribed passage bound still vanishes after multiplication by the
    reciprocal simplicity bound, under the exact d⁷/n → 0 regime. -/
theorem passage_cost_tends_zero {d : ℕ → ℝ} (growth : Tendsto d atTop atTop)
    (sparse : Tendsto (fun n : ℕ => d n^7/(n:ℝ)) atTop (𝓝 0)) (p A c : ℝ) (cp : 0<c) (Ap : 0≤A) :
    Tendsto (fun n : ℕ => Real.exp (p*d n^2)*(A*(1+d n^2)*(1+Real.log (d n))*Real.exp (-c*(n/d n^5)))) atTop (𝓝 0) := by
  let b := max (p+1) 1
  have bp : 0<b := zero_lt_one.trans_le (le_max_right _ _)
  have small := sparse.eventually (gt_mem_nhds (div_pos cp bp))
  have lim3 : Tendsto (fun n : ℕ => (d n)^3*Real.exp (-(d n))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp growth
  have lim : Tendsto (fun n => (4*A)*((d n)^3*Real.exp (-(d n)))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x:=4*A)).mul lim3
  apply squeeze_zero' _ _ lim
  · filter_upwards [growth.eventually (eventually_ge_atTop (1:ℝ))] with n d1
    have logp := Real.log_nonneg d1
    positivity
  filter_upwards [small,growth.eventually (eventually_ge_atTop (1:ℝ)),eventually_ge_atTop (1:ℕ)] with n h d1 n1
  have dp : 0<d n := by linarith
  have np : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have cross := (div_lt_div_iff₀ np bp).mp h
  have gap : b*(d n)^2≤c*((n:ℝ)/d n^5) := by
    rw [←mul_div_assoc]; apply (le_div_iff₀ (pow_pos dp 5)).mpr; nlinarith only [cross]
  have major := mul_le_mul_of_nonneg_right (le_max_left (p+1) 1) (sq_nonneg (d n))
  have d2 : d n≤d n^2 := by nlinarith only [mul_nonneg dp.le (sub_nonneg.mpr d1)]
  have exp := Real.exp_le_exp.mpr (by nlinarith only [major,gap,d2] : p*d n^2+-c*(n/d n^5)≤ -d n)
  have log := Real.log_le_sub_one_of_pos dp
  have denom : 1+d n^2≤2*d n^2 := by nlinarith only [d2,d1]
  have pol := mul_le_mul denom (show 1+Real.log (d n)≤2*d n by linarith) (by linarith [Real.log_nonneg d1]) (by positivity)
  have main := mul_le_mul (mul_le_mul_of_nonneg_left pol Ap) exp (Real.exp_pos _).le (by positivity)
  rw [Real.exp_add] at main
  convert main using 1 <;> ring

end GTAll.ClockMargins

namespace GTAll.ClockMargins
open Filter
open scoped Topology
set_option autoImplicit false

/-- The original two endpoint errors also vanish after conditioning. -/
theorem conditioned_endpoint_limits {d : ℕ → ℝ} (growth : Tendsto d atTop atTop)
    (sparse : Tendsto (fun n : ℕ => d n^7/(n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => Real.exp (96*d n^2)*Real.exp (-(n/d n^3))) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => Real.exp (96*d n^2)*(2*Real.exp (-2*(n:ℝ)^(1/3:ℝ)))) atTop (𝓝 0) := by
  have tail := sparse.eventually (gt_mem_nhds zero_lt_one)
  have common : ∀ᶠ n : ℕ in atTop,1≤d n ∧ d n^7≤n := by
    filter_upwards [growth.eventually (eventually_ge_atTop (1:ℝ)),tail,eventually_ge_atTop (1:ℕ)] with n dn sm np
    have pos : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
    exact ⟨dn,((div_lt_one pos).mp sm).le⟩
  constructor
  · apply squeeze_zero' (Filter.Eventually.of_forall (fun _ => by positivity)) _
      (passage_cost_tends_zero growth sparse 96 1 1 zero_lt_one zero_le_one)
    filter_upwards [common] with n h
    have dp : 0<d n := by linarith only [h.1]
    have bound := div_le_div_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) n) (pow_pos dp 3) (pow_le_pow_right₀ h.1 (by decide : 3≤5))
    have cost := Real.exp_le_exp.mpr (neg_le_neg bound)
    have pref : 1≤1*(1+d n^2)*(1+Real.log (d n)) :=
      one_le_mul_of_one_le_of_one_le (by nlinarith only [sq_nonneg (d n)]) (by linarith [Real.log_nonneg h.1])
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    exact cost.trans (by simpa only [one_mul,neg_one_mul] using le_mul_of_one_le_left (Real.exp_pos _).le pref)
  · have lim : Tendsto (fun n => 2*Real.exp (-d n)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x:=(2:ℝ))).mul (Real.tendsto_exp_neg_atTop_nhds_zero.comp growth)
    apply squeeze_zero' (Filter.Eventually.of_forall (fun _ => by positivity)) _ lim
    filter_upwards [common,growth.eventually (eventually_ge_atTop ((97:ℝ)^3))] with n h large
    have dp : 0<d n := by linarith only [h.1]
    have cube : (97*d n^2)^3≤(n:ℝ) := by
      apply le_trans _ h.2
      convert mul_le_mul_of_nonneg_right large (pow_nonneg dp.le 6) using 1 <;> ring
    have root := Real.rpow_le_rpow (by positivity) cube (by norm_num : (0:ℝ)≤1/3)
    rw [←Real.rpow_natCast (97*d n^2) 3,←Real.rpow_mul (by positivity)] at root
    norm_num at root
    have sq := mul_nonneg dp.le (sub_nonneg.mpr h.1)
    have decay := Real.exp_le_exp.mpr (by nlinarith only [root,sq,h.1] : 96*d n^2+-2*(n:ℝ)^(1/3:ℝ)≤ -d n)
    rw [Real.exp_add] at decay
    convert mul_le_mul_of_nonneg_left decay (by norm_num : (0:ℝ)≤2) using 1; ring
end GTAll.ClockMargins
