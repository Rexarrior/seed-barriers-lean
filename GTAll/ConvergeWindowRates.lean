import GTAll.EarlyQueueRates

namespace GTAll.Quenched
open Filter Topology

/-- Consequences of the precise two-sided open growth window used in the
component theorem, including the scales for unconditional count concentration. -/
theorem component_window_rates {d : ℕ → ℝ}
    (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0)) :
    Tendsto d atTop atTop ∧ Tendsto (fun n : ℕ => (d n)^4/n) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => (d n)^3/n) atTop (𝓝 0) := by
  have ns : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have growth : Tendsto d atTop atTop := by
    apply tendsto_atTop_mono' atTop _ ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<(9:ℝ)⁻¹)).comp ns)
    filter_upwards [pos,lower.eventually (gt_mem_nhds zero_lt_one)] with n hd h
    exact le_of_lt ((div_lt_one hd).mp h)
  have inv : Tendsto (fun n => (d n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp growth
  have seven (n : ℕ) : ((n:ℝ)^((7:ℝ)⁻¹))^7=(n:ℝ) := Real.rpow_inv_natCast_pow (Nat.cast_nonneg n) (by decide)
  have h7 : Tendsto (fun n : ℕ => (d n)^7/n) atTop (𝓝 0) := by simpa only [div_pow,seven,zero_pow (by decide : 7≠0)] using upper.pow 7
  have h4 := h7.mul (inv.pow 3)
  have h3 := h7.mul (inv.pow 4)
  simp only [zero_mul] at h3 h4
  refine ⟨growth,h4.congr' ?_,h3.congr' ?_⟩ <;> filter_upwards [pos,eventually_gt_atTop (0:ℕ)] with n hd hn
  · have np : 0<(n:ℝ) := by exact_mod_cast hn
    field_simp; ring
  · have np : 0<(n:ℝ) := by exact_mod_cast hn
    field_simp; ring

end GTAll.Quenched
