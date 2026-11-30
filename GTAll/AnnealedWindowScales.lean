import GTAll.AnnealedFirstMaximizer

namespace GTAll.ERCenter
open Filter Topology Real

theorem varying_second_atom_ratio {q s u d : ℕ → ℝ} {q₀ c : ℝ} (qp : 0<q₀) (cp : 0<c)
    (growth : Tendsto d atTop atTop) (data : ∀ᶠ n in atTop, q₀/2≤s n ∧ 0≤u n ∧
      s n=q n-u n ∧ u n=(1-c/d n)/d n) :
    Tendsto (fun n => q n/s n) atTop (𝓝 1) := by
  have inv := tendsto_inv_atTop_zero.comp growth
  have price : Tendsto (fun n => (d n)⁻¹/(q₀/2)) atTop (𝓝 0) := by simpa using inv.div_const (q₀/2)
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ price
  filter_upwards [data,growth.eventually_gt_atTop 0] with n h hd
  obtain ⟨sg,un,e,f⟩ := h
  have sp := (half_pos qp).trans_le sg
  have a : q n/s n-1=u n/s n := by
    apply (eq_div_iff sp.ne').mpr
    field_simp
    linarith
  have u1 : u n≤(d n)⁻¹ := by
    rw [f,←one_div]
    exact div_le_div_of_nonneg_right (sub_le_self _ (div_nonneg cp.le hd.le)) hd.le
  rw [Real.dist_eq,a,abs_of_nonneg (div_nonneg un sp.le)]
  exact (div_le_div_of_nonneg_right u1 sp.le).trans
    (div_le_div_of_nonneg_left (inv_nonneg.mpr hd.le) (half_pos qp) sg)

theorem width_inverse_limit {d q : ℕ → ℝ}
    (positive : ∀ᶠ n in atTop, 0≤d n ∧ q n∈Set.Icc 0 1)
    (small : Tendsto (fun n : ℕ => d n^3/n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (sqrt (n/(q n*d n^3)))⁻¹) atTop (𝓝 0) := by
  have sq : Tendsto (fun n : ℕ => q n*d n^3/n) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ small
    · filter_upwards [positive] with n h
      exact div_nonneg (mul_nonneg h.2.1 (pow_nonneg h.1 _)) (Nat.cast_nonneg n)
    · filter_upwards [positive] with n h
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (pow_nonneg h.1 _) h.2.2) (Nat.cast_nonneg n)
  simpa only [←sqrt_inv,inv_div,sqrt_zero] using sq.sqrt

end GTAll.ERCenter
