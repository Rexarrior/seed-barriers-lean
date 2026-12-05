import GTAll.EarlyQueueRates

namespace GTAll.Quenched
open Filter Topology Real

/-- Exact quantitative reason for the strict lower growth restriction in
the last sentence of the proof of the early queue lemma. -/
theorem ninth_price_square {n d q : ℝ} (np : 0<n) (dp : 0<d) (qp : 0<q) :
    (n/(d^6*sqrt (n/(q*d^3))))^2=q*(n^((9:ℝ)⁻¹)/d)^9 := by
  have root : (n^((9:ℝ)⁻¹))^9=n := Real.rpow_inv_natCast_pow np.le (by decide : 9≠0)
  rw [div_pow,mul_pow,sq_sqrt (div_nonneg np.le (mul_nonneg qp.le (pow_nonneg dp.le _))),div_pow,
    root]
  field_simp
  ring

theorem ninth_price_vanishes_iff {d q : ℕ → ℝ} {q₀ : ℝ} (qp : 0<q₀)
    (pos : ∀ᶠ n in atTop,0<d n) (band : ∀ᶠ n in atTop,q₀≤q n ∧ q n≤1) :
    Tendsto (fun n : ℕ => n/(d n^6*sqrt (n/(q n*d n^3)))) atTop (𝓝 0) ↔
      Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0) := by
  let x (n : ℕ) := (n:ℝ)^((9:ℝ)⁻¹)/d n
  let y (n : ℕ) := n/(d n^6*sqrt ((n:ℝ)/(q n*d n^3)))
  have facts : ∀ᶠ n in atTop,0≤x n ∧ 0≤y n ∧ y n^2=q n*x n^9 := by
    filter_upwards [pos,band,eventually_gt_atTop (0:ℕ)] with n dp qq nz
    have np : 0<(n:ℝ) := by exact_mod_cast nz
    exact ⟨div_nonneg (rpow_nonneg np.le _) dp.le,div_nonneg np.le (mul_nonneg (pow_nonneg dp.le _) (sqrt_nonneg _)),
      ninth_price_square np dp (qp.trans_le qq.1)⟩
  change Tendsto y atTop (𝓝 0) ↔ Tendsto x atTop (𝓝 0)
  constructor
  · intro price
    have upper : Tendsto (fun n => y n^2/q₀) atTop (𝓝 0) := by simpa using (price.pow 2).div_const q₀
    have lim : Tendsto (fun n => x n^9) atTop (𝓝 0) := by
      apply squeeze_zero' _ _ upper
      · filter_upwards [facts] with n f; exact pow_nonneg f.1 _
      · filter_upwards [facts,band] with n f h
        apply (le_div_iff₀ qp).mpr
        rw [f.2.2,mul_comm (x n^9) q₀]
        exact mul_le_mul_of_nonneg_right h.1 (pow_nonneg f.1 _)
    have rp : 0<(9:ℝ)⁻¹ := by norm_num
    have cont : Tendsto (fun y : ℝ => y^((9:ℝ)⁻¹)) (𝓝 0) (𝓝 ((0:ℝ)^((9:ℝ)⁻¹))) :=
      (Real.continuous_rpow_const rp.le).continuousAt.tendsto
    have root := cont.comp lim
    rw [Real.zero_rpow rp.ne'] at root
    refine root.congr' ?_
    filter_upwards [facts] with n f
    exact Real.pow_rpow_inv_natCast f.1 (by decide : 9≠0)
  · intro ratio
    have limit : Tendsto (fun n => y n^2) atTop (𝓝 0) := by
      have up := ratio.pow 9
      rw [zero_pow (by decide : 9≠0)] at up
      apply squeeze_zero' (Eventually.of_forall (fun _ => sq_nonneg _)) _ up
      filter_upwards [facts,band] with n f h
      rw [f.2.2]
      exact mul_le_of_le_one_left (pow_nonneg f.1 _) h.2
    have root := limit.sqrt
    rw [Real.sqrt_zero] at root
    refine root.congr' ?_
    filter_upwards [facts] with n f
    exact Real.sqrt_sq f.2.1

end GTAll.Quenched
