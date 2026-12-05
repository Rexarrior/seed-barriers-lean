import GTAll.EarlyQueueRates
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace GTAll.Quenched
open Filter Real Topology Asymptotics

private theorem deadline_term {d : ℕ → ℝ} (c : ℝ) (cp : 0<c) (j a k : ℕ) (small : a≤5)
    (pos : ∀ᶠ n in atTop,0<d n)
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (n:ℝ)^j*exp (-c*(n:ℝ)/((d n)^a*(log n)^k))) atTop (𝓝 0) := by
  let x (n : ℕ) : ℝ := (n:ℝ)^((7:ℝ)⁻¹)
  have ns : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have grow : Tendsto x atTop atTop := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<(7:ℝ)⁻¹)).comp ns
  have id (n : ℕ) : (x n)^7=(n:ℝ) := Real.rpow_inv_natCast_pow (Nat.cast_nonneg n) (by decide : 7≠0)
  have pay := ((isLittleO_log_rpow_rpow_atTop (k:ℝ) (by norm_num : (0:ℝ)<(7:ℝ)⁻¹)).comp_tendsto ns).bound zero_lt_one
  have good : ∀ᶠ n : ℕ in atTop, x n ≤ (n:ℝ)/((d n)^a*(log n)^k) := by
    filter_upwards [pay,pos,upper.eventually (gt_mem_nhds zero_lt_one),grow.eventually_ge_atTop 1,
      ns.eventually_gt_atTop 1] with n logs dp hcap xp np
    have lp : 0<log (n:ℝ) := log_pos np
    have xp' : 0<x n := lt_of_lt_of_le zero_lt_one xp
    have lcap : (log n)^k≤x n := by
      simpa only [Function.comp_apply,Real.norm_eq_abs,Real.rpow_natCast,abs_of_nonneg (pow_nonneg lp.le k),
        one_mul,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) ((7:ℝ)⁻¹))] using logs
    have dcap : d n≤x n := ((div_lt_one xp').mp hcap).le
    have bound := (pow_le_pow_left₀ dp.le dcap a).trans (pow_le_pow_right₀ xp small)
    apply (le_div_iff₀ (mul_pos (pow_pos dp _) (pow_pos lp _))).mpr
    calc
      _ ≤ x n*((x n)^5*x n) := mul_le_mul_of_nonneg_left
        (mul_le_mul bound lcap (pow_nonneg lp.le _) (pow_nonneg xp'.le _)) xp'.le
      _ = n := by rw [←id n]; ring
  have q := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (7*j:ℕ) c cp).comp grow
  have limit : Tendsto (fun n : ℕ => (n:ℝ)^j*exp (-c*x n)) atTop (𝓝 0) := by
    refine q.congr' ?_
    filter_upwards with n
    simp only [Function.comp_apply,Real.rpow_natCast,pow_mul,id]
  apply squeeze_zero' _ _ limit
  · exact Filter.Eventually.of_forall (fun n => mul_nonneg (pow_nonneg (Nat.cast_nonneg n) _) (exp_pos _).le)
  · filter_upwards [good] with n h
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (Nat.cast_nonneg n) _)
    apply exp_le_exp.mpr
    simpa only [mul_div_assoc] using mul_le_mul_of_nonpos_left h (neg_nonpos.mpr cp.le)

/-- The explicit error in the physical deadline assertion is smaller than
    every fixed power of n on the manuscript's full upper growth range. -/
theorem deadline_error_decay {d : ℕ → ℝ} (C c₇ c₈ : ℝ) (p₇ : 0<c₇) (p₈ : 0<c₈)
    (pos : ∀ᶠ n in atTop,0<d n)
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0)) (j : ℕ) :
    Tendsto (fun n : ℕ => (n:ℝ)^j*(C*(n+1)*exp (-c₇*n/((d n)^5*(log n)^10))+
      C*exp (-c₈*n/((d n)^4*(log n)^2)))) atTop (𝓝 0) := by
  have one := deadline_term c₇ p₇ j 5 10 le_rfl pos upper
  have two := deadline_term c₇ p₇ (j+1) 5 10 le_rfl pos upper
  have three := deadline_term c₈ p₈ j 4 2 (by decide) pos upper
  have h := tendsto_const_nhds (x:=C) |>.mul ((two.add one).add three)
  simp only [zero_add,mul_zero] at h
  refine h.congr' ?_
  filter_upwards with n
  simp only [Pi.mul_apply,Pi.add_apply,pow_succ]; ring

end GTAll.Quenched
