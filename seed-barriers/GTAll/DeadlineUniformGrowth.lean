import GTAll.DeadlineReplacementLimits

namespace GTAll.Quenched
open Filter Topology Real

/-- Numerical requirements for the size of the common window, the error in
the stationary derivative, and fitting the ceiling inside n all hold beyond
one n₀ before revealing any graph, seed set, or q₂ in its allowed range. -/
theorem deadline_uniform_growth {d : ℕ → ℝ} (C : ℝ) (Cp : 0<C)
    (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, 2≤d n ∧ C≤d n ∧ 2≤log n ∧ C≤log n ∧ d n/(n:ℝ)<1 ∧
      C*(log n)^2≤d n ∧ C≤(n:ℝ)/((d n)^4*(log n)^2) ∧
      C*(n:ℝ)/(d n)^3+1≤n ∧ C≤(n:ℝ)/(d n)^3 := by
  have ns : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have lg := tendsto_log_atTop.comp ns
  have all := deadline_mask_small_terms 2 pos lower upper
  have dG := (component_window_rates pos lower upper).1
  have d1 := (deadline_mask_small_terms 0 pos lower upper).2 1 (by decide)
  have d3 := (component_window_rates pos lower upper).2.2
  have ε := one_div_pos.mpr Cp
  filter_upwards [ns.eventually_ge_atTop 2,dG.eventually_ge_atTop 2,dG.eventually_ge_atTop C,
    lg.eventually_ge_atTop 2,lg.eventually_ge_atTop C,dG.eventually_ge_atTop (2*C),
    all.1.eventually (gt_mem_nhds ε),(all.2 4 (by decide)).eventually (gt_mem_nhds ε),
    d1.eventually (gt_mem_nhds zero_lt_one),d3.eventually (gt_mem_nhds ε)] with n nn dd big ll lbig dC r₁ r₂ r₃ r₄
  have np : 0<(n:ℝ) := by linarith only [nn]
  have dp : 0<d n := by linarith only [dd]
  have lp : 0<log n := by change 2≤log n at ll; linarith only [ll]
  change (log n)^2/d n<1/C at r₁
  change (d n)^4*(log n)^2/(n:ℝ)<1/C at r₂
  change (d n)^3/(n:ℝ)<1/C at r₄
  have slope := (div_lt_div_iff₀ dp Cp).mp r₁
  have room := (div_lt_div_iff₀ np Cp).mp r₂
  have cap := (div_lt_div_iff₀ np Cp).mp r₄
  have one : 1≤d n := by linarith only [dd]
  have C₂ : 2*C≤(d n)^3 := dC.trans (by simpa using pow_le_pow_right₀ one (by decide : 1≤3))
  have small : C*(n:ℝ)/(d n)^3≤(n:ℝ)/2 := by
    rw [div_le_div_iff₀ (pow_pos dp _) (by norm_num : (0:ℝ)<2)]
    linarith only [mul_le_mul_of_nonneg_left C₂ np.le]
  refine ⟨dd,big,ll,lbig,?_,by linarith only [slope],?_,by linarith only [small,nn],?_⟩
  · simpa using r₃
  · apply (le_div_iff₀ (mul_pos (pow_pos dp 4) (sq_pos_of_pos lp))).mpr
    linarith only [room]
  · apply (le_div_iff₀ (pow_pos dp 3)).mpr
    linarith only [cap]

end GTAll.Quenched
