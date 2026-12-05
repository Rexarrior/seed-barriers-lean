import GTAll.DeadlineMaskRates

namespace GTAll.Quenched
open Filter Topology Real

/-- The entire deterministic error from the quadratic binomial replacement
is o(A₀) and the roundoff plus mass error is o(t₀/log² n), on the open d window. -/
theorem deadline_replacement_limits {d : ℕ → ℝ} (C₁ C₂ C₃ : ℝ)
    (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (C₁*n/(d n)^6+C₂/(d n)+C₃*n/(d n)^8)/
      ((n:ℝ)/((d n)^4*(log n)^5))) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => ((d n)+C₁*(d n)*((n:ℝ)/((d n)^4*(log n)^5)))/
      ((n:ℝ)/((d n)^3*(log n)^2))) atTop (𝓝 0) := by
  have ns : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have gl := component_window_rates pos lower upper
  have inv := tendsto_inv_atTop_zero.comp gl.1
  have il := tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp ns)
  have small := deadline_mask_small_terms 5 pos lower upper
  have big := (deadline_mask_small_terms 2 pos lower upper).2 4 (by decide)
  have α := (small.1.mul inv).const_mul C₁
  have β := (small.2 3 (by decide)).const_mul C₂
  have γ := (small.1.mul (inv.pow 3)).const_mul C₃
  have rhs := (α.add β).add γ
  have cap := big.add ((il.pow 3).const_mul C₁)
  simp only [zero_mul,mul_zero,zero_add,add_zero,zero_pow (by decide : 3≠0)] at rhs cap
  have nz := ns.eventually_gt_atTop 1
  constructor
  · refine rhs.congr' ?_
    filter_upwards [pos,nz] with n hd hn
    have np := zero_lt_one.trans hn
    have lp := log_pos hn
    dsimp only [Function.comp_apply,Pi.mul_apply,Pi.add_apply,Pi.pow_apply,Pi.inv_apply,Pi.div_apply]
    field_simp; ring
  · refine cap.congr' ?_
    filter_upwards [pos,nz] with n hd hn
    have np := zero_lt_one.trans hn
    have lp := log_pos hn
    dsimp only [Function.comp_apply,Pi.mul_apply,Pi.add_apply,Pi.pow_apply,Pi.inv_apply,Pi.div_apply]
    field_simp; ring

end GTAll.Quenched
