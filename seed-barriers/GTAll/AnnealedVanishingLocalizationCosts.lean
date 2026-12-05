import GTAll.AnnealedLocalizationScale
import GTAll.ConvergeWindowRates

namespace GTAll.ERCenter
open Filter Topology Real

theorem explicit_localization_cost_limit {d : ℕ → ℝ} (growth : Tendsto d atTop atTop)
    (A B : ℝ) : Tendsto (fun n => A/d n+B/sqrt (sqrt (d n))) atTop (𝓝 0) := by
  have i := tendsto_inv_atTop_zero.comp growth
  have s : Tendsto Real.sqrt atTop atTop := by
    exact (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).congr
      (fun u => (Real.sqrt_eq_rpow u).symm)
  have j := tendsto_inv_atTop_zero.comp (s.comp (s.comp growth))
  simpa only [div_eq_mul_inv,mul_zero,add_zero] using
    ((tendsto_const_nhds (x:=A)).mul i).add ((tendsto_const_nhds (x:=B)).mul j)

theorem window_seventh_power {d : ℕ → ℝ} (pos : ∀ᶠ n in atTop,0<d n)
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop,(d n)^7≤n := by
  filter_upwards [pos,upper.eventually (gt_mem_nhds zero_lt_one),eventually_gt_atTop (0:ℕ)] with n dp ratio nz
  have np : 0<(n:ℝ) := by exact_mod_cast nz
  have h := ((div_lt_one (Real.rpow_pos_of_pos np _)).mp ratio).le
  exact (pow_le_pow_left₀ dp.le h 7).trans_eq (Real.rpow_inv_natCast_pow np.le (by decide : 7≠0))

/-- On the chosen strip the error charge from the exact natural floor and
the nonconstant mean shift is small compared with any fixed fraction of
the true width, uniformly in all q₂∈(0,1]. -/
theorem actual_shift_absorption (L x ε : ℝ) (ep : 0<ε) :
    ∀ᶠ d : ℝ in atTop,∀ w : ℝ,d^2≤w →
    1+|x*w| *(2*L/d^2)≤ε*w/2 := by
  filter_upwards [eventually_ge_atTop (1:ℝ),inverse_small (1+|x| *(2*L)) 2 (by decide) (ε/2) (half_pos ep)]
    with d d1 price
  intro w lower
  have wp := (sq_pos_of_pos (zero_lt_one.trans_le d1)).trans_le lower
  have d2 := sq_pos_of_pos (zero_lt_one.trans_le d1)
  rw [abs_mul,abs_of_pos wp]
  have sp : 1≤w/d^2 := (one_le_div d2).mpr lower
  have budget := mul_le_mul_of_nonneg_left price.le wp.le
  calc
    1+|x| *w*(2*L/d^2) ≤ w/d^2+|x| *w*(2*L/d^2) := add_le_add_right sp _
    _ = w*((1+|x| *(2*L))/d^2) := by ring
    _ ≤ w*(ε/2) := budget
    _ = ε*w/2 := by ring

end GTAll.ERCenter
