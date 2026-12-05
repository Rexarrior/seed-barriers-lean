import GTAll.DeadlineMaskRates
namespace GTAll.Quenched
open Real Filter Topology
/-- All three deterministic terms of the terminal/reference indicator
comparison vanish under the article's degree regime. No rate is
assumed for the frozen queue residual or its small-ball strip. -/
theorem original_terminal_rank_prices_vanish {d : ℕ → ℝ} (A U B T qmin lo c : ℝ)
    (qp : 0<qmin) (lp : 0<lo) (Bp : 0<B)
    (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0)) :
    let short (n : ℕ) := (32*B/c^3)*(d n)^5/n
    let far (n : ℕ) := 16*(A+U*B)^2*B*T/(qmin*sqrt qmin*lo^2*B^2*d n/(16*(log n)^4))^2
    let near (n : ℕ) := (128*(A+2*U*B)^2*4+32*(2*U*B)^2)*B*T/log n
    Tendsto short atTop (𝓝 0) ∧ Tendsto far atTop (𝓝 0) ∧ Tendsto near atTop (𝓝 0) := by
  intro short far near
  have fifth := (deadline_mask_small_terms 0 pos lower upper).2 5 (by decide)
  simp only [pow_zero,mul_one] at fifth
  have thin := (deadline_mask_small_terms 4 pos lower upper).1
  have L := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have inv := tendsto_inv_atTop_zero.comp L
  have short0 := fifth.const_mul (32*B/c^3)
  have near0 := inv.const_mul ((128*(A+2*U*B)^2*4+32*(2*U*B)^2)*B*T)
  simp only [mul_zero] at short0 near0
  refine ⟨?_,?_,?_⟩
  · simpa only [short,mul_div_assoc] using short0
  · let coeff := qmin*sqrt qmin*lo^2*B^2
    have cn : coeff≠0 := ne_of_gt (by dsimp only [coeff]; positivity)
    have rat := (thin.const_mul (16/coeff)).pow 2
    have bound := rat.const_mul (16*(A+U*B)^2*B*T)
    simp only [mul_zero,zero_pow (by decide : 2≠0)] at bound
    apply bound.congr'
    filter_upwards [pos,L.eventually_gt_atTop 0] with n dn logn
    change 16*(A+U*B)^2*B*T*((16/coeff)*((log n)^4/d n))^2=16*(A+U*B)^2*B*T/(coeff*d n/(16*(log n)^4))^2
    field_simp [cn,dn.ne',logn.ne']
  · simpa only [near,div_eq_mul_inv,Function.comp_apply] using near0
end GTAll.Quenched
