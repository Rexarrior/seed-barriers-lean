import GTAll.DeadlineMaskRates

namespace GTAll.Quenched
open Filter Topology Real

/-- The *unnormalized* printed profile price is negligible compared with
the individual sample tolerance d A₀. This is the normalization needed for
the last mask inequality, before averaging any graph-energy estimate. -/
theorem profile_mask_tolerance_limit {d : ℕ → ℝ} {B : ℝ} (bp : 0<B)
    (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (sqrt n/d n+n/(d n)^5+1)/(d n*(B*n/(d n)^4/(log n)^5))) atTop (𝓝 0) := by
  let ℓ (n : ℕ) := log (n:ℝ)
  have p₁ := (deadline_mask_small_terms 10 pos lower upper).2 4 (by decide)
  have p₂ := (deadline_mask_small_terms 5 pos lower upper).1
  have p₃ := (deadline_mask_small_terms 5 pos lower upper).2 3 (by decide)
  have dg := (component_window_rates pos lower upper).1
  have nz := eventually_gt_atTop (0:ℕ)
  have lg := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  have first : Tendsto (fun n : ℕ => (d n)^2*(ℓ n)^5/sqrt n) atTop (𝓝 0) := by
    have ss := p₁.sqrt
    rw [sqrt_zero] at ss
    apply ss.congr'
    filter_upwards [pos,nz,lg.eventually_gt_atTop 0] with n dp npos lp
    have np : 0<(n:ℝ) := by exact_mod_cast npos
    have val : ((d n)^2*(ℓ n)^5/sqrt n)^2=(d n)^4*(log n)^10/n := by
      rw [div_pow,sq_sqrt np.le]; dsimp only [ℓ]; ring
    rw [←val,sqrt_sq (by dsimp only [ℓ]; positivity)]
  have inv := (tendsto_inv_atTop_zero (𝕜:=ℝ)).comp dg
  have others := (first.add (p₂.mul inv)).add p₃
  have total := others.div_const B
  simp only [mul_zero,add_zero,zero_add,zero_div] at total
  apply total.congr'
  filter_upwards [pos,nz,lg.eventually_gt_atTop 0] with n dp npos lp
  have np : 0<(n:ℝ) := by exact_mod_cast npos
  have sn := sqrt_pos.mpr np
  dsimp only [ℓ,Function.comp_apply]
  field_simp [dp.ne',lp.ne',np.ne',bp.ne',sn.ne']
  ring_nf
  all_goals try rw [sq_sqrt np.le]
  all_goals ring
end GTAll.Quenched
