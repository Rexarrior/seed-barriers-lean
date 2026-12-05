import GTAll.DeadlineObserverRanks

namespace GTAll.Service
open Filter Topology Real GTAll.Quenched

/-- The original floor, ceiling and both sample-independent cutoff constraints
hold uniformly in the entire projected range of stationary ranks. The
sample-size threshold is outside both q₂ and the minimizing rank. -/
theorem deadline_uniform_observer_ranks {d : ℕ → ℝ} {B J K₀ Z C qmin : ℝ}
    (Bp : 0<B) (Jp : 3≤J) (Kp : B<K₀) (zp : 0<Z) (cp : 0<C) (qp : 0<qmin)
    (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop,∀ q F : ℝ,qmin≤q → q≤1 →
      let H := B*n/(d n)^4
      let Δ := H/(log n)^2
      let l := ⌊F-(J+1)*Δ⌋₊
      let b := ⌊F-J*Δ⌋₊
      let u := ⌈F-(J-1)*Δ⌉₊
      let R := ⌈C*n/(d n)^3⌉₊
      let K := ⌈K₀*n/(q*(d n)^4)⌉₊
      H/Z≤F → F≤H → 0≤F-(J+1)*Δ ∧ 0<l ∧ l<b ∧ b<u ∧ u≤⌊F⌋₊ ∧ u<K ∧ u≤n ∧ R≤n ∧
        C*n/(d n)^3≤(R:ℝ) ∧ (R:ℝ)≤(C+1)*((n:ℝ)/(d n)^3) := by
  have g := deadline_uniform_growth C cp pos lower upper
  have w := deadline_uniform_growth (2/B) (by positivity) pos lower upper
  have dg := (component_window_rates pos lower upper).1
  have ns : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have lg := tendsto_log_atTop.comp ns
  have big := deadline_uniform_growth 1 zero_lt_one pos lower upper
  filter_upwards [ns.eventually_gt_atTop 0,g,w,big,dg.eventually_ge_atTop B,
    lg.eventually_ge_atTop ((J+2)*Z)] with n np gc gw gone db jl
  obtain ⟨d2,_,l2,_,_,_,_,ceilRoom,_⟩ := gc
  have d1 : 1≤d n := by linarith only [d2]
  have dp := zero_lt_one.trans_le d1
  have l1 : 1≤log n := by linarith only [l2]
  have lp := zero_lt_one.trans_le l1
  have room : (J+2)*Z≤(log n)^2 := jl.trans (by simpa only [pow_two] using le_mul_of_one_le_right lp.le l1)
  have wide₀ := mul_le_mul_of_nonneg_left gw.2.2.2.2.2.2.1 Bp.le
  have wide : 2≤(B*n/(d n)^4)/(log n)^2 := by
    convert wide₀ using 1 <;> field_simp
  have Bcap := db.trans (by simpa only [pow_one] using pow_le_pow_right₀ d1 (by decide : 1≤4))
  have inside : B*n/(d n)^4≤n := (div_le_iff₀ (pow_pos dp _)).mpr
    ((mul_le_mul_of_nonneg_right Bcap np.le).trans_eq (mul_comm _ _))
  intro q F qq q1
  dsimp only
  intro low high
  exact deadline_observer_ranks np dp (qp.trans_le qq) q1 Bp zp cp.le Kp lp Jp wide low high room inside
    gone.2.2.2.2.2.2.2.2 ceilRoom

end GTAll.Service
