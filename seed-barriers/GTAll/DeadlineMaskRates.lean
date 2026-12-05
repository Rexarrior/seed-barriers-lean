import GTAll.DeadlineDecay
import GTAll.ConvergeWindowRates

namespace GTAll.Quenched
open Filter Real Topology Asymptotics

/-- All fixed logarithmic losses in the initial mass mask, the two-hit
replacement, and the integer cap vanish uniformly on the original open window. -/
theorem deadline_mask_small_terms {d : ℕ → ℝ} (k : ℕ)
    (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (log n)^k/d n) atTop (𝓝 0) ∧
      ∀ j : ℕ,j≤6 → Tendsto (fun n : ℕ => (d n)^j*(log n)^k/n) atTop (𝓝 0) := by
  have ns : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have nz : ∀ᶠ n : ℕ in atTop,1<(n:ℝ) := ns.eventually_gt_atTop 1
  have logs (a : ℝ) (ha : 0<a) : Tendsto (fun n : ℕ => (log n)^k/(n:ℝ)^a) atTop (𝓝 0) := by
    have raw := ((isLittleO_log_rpow_rpow_atTop (k:ℝ) ha).comp_tendsto ns).tendsto_div_nhds_zero
    simpa only [Function.comp_apply,Real.rpow_natCast] using raw
  have small := (logs _ (by norm_num : (0:ℝ)<(9:ℝ)⁻¹)).mul lower
  simp only [mul_zero] at small
  constructor
  · refine small.congr' ?_
    filter_upwards [nz] with n hn
    have rp := Real.rpow_pos_of_pos (zero_lt_one.trans hn) ((9:ℝ)⁻¹)
    change (log n)^k/(n:ℝ)^((9:ℝ)⁻¹)*((n:ℝ)^((9:ℝ)⁻¹)/d n)=(log n)^k/d n
    field_simp
  · intro j hj
    let x (n : ℕ) := (n:ℝ)^((7:ℝ)⁻¹)
    have xx : Tendsto x atTop atTop := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<(7:ℝ)⁻¹)).comp ns
    apply squeeze_zero' _ _ (logs _ (by norm_num : (0:ℝ)<(7:ℝ)⁻¹))
    · filter_upwards [pos,nz] with n d₀ hn
      have ll := Real.log_pos hn
      positivity
    · filter_upwards [pos,nz,xx.eventually_ge_atTop 1,upper.eventually (gt_mem_nhds zero_lt_one)] with n d₀ hn x1 upp
      have xp : 0<x n := zero_lt_one.trans_le x1
      have dx : d n≤x n := ((div_lt_one xp).mp upp).le
      have pow := (pow_le_pow_left₀ d₀.le dx j).trans (pow_le_pow_right₀ x1 hj)
      have ln := pow_nonneg (Real.log_pos hn).le k
      apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right pow ln) (Nat.cast_nonneg n)).trans_eq
      have eq : (x n)^7=(n:ℝ) := Real.rpow_inv_natCast_pow (Nat.cast_nonneg n) (by decide : 7≠0)
      change (x n)^6*(log n)^k/(n:ℝ)=(log n)^k/x n
      apply (div_eq_div_iff (zero_lt_one.trans hn).ne' xp.ne').mpr
      rw [←eq]
      ring

end GTAll.Quenched
