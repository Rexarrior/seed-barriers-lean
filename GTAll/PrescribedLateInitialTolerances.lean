import GTAll.PrescribedLateComparisonScale
namespace GTAll.Prescribed
open Filter Topology Real

/-- Divergence of the minimum physical drift tolerance at the exact
sixth-root time. The same argument supplies n h₀ → ∞ in both windows,
regardless of the sign of b. -/
theorem physical_bridge_initial_tolerances {d K : ℕ → ℝ} {lo : ℝ} (lp : 0<lo)
    (dg : Tendsto d atTop atTop) (sparse : Tendsto (fun n : ℕ => (d n)^4/n) atTop (𝓝 0))
    (coef : ∀ᶠ n in atTop,lo*(d n)^2≤K n ∧ K n≤4*(d n)^2) :
    let J (n : ℕ) := (d n)^2+log ((n:ℝ)+2)
    let θ (n : ℕ) := (K n*J n/n)^((6:ℝ)⁻¹)
    let h n := θ n/K n
    let Ψ (n : ℕ) := sqrt (n*J n/K n)
    (∀ᶠ n in atTop,0<h n ∧ n*(K n)^2*(h n)^3=Ψ n ∧ (d n)^2*h n≤1) ∧
    Tendsto Ψ atTop atTop ∧ Tendsto (fun n : ℕ => n*h n) atTop atTop ∧
      Tendsto (fun n : ℕ => n*d n*K n*(h n)^2) atTop atTop := by
  intro J θ h Ψ
  have d1 := dg.eventually_ge_atTop 1
  have pos := ((coef.and d1).and (eventually_gt_atTop (0:ℕ))).mono (fun n v => by
    have dp := zero_lt_one.trans_le v.1.2
    have kp := (mul_pos lp (sq_pos_of_pos dp)).trans_le v.1.1.1
    have logs := log_nonneg (by linarith only [Nat.cast_nonneg (α:=ℝ) n] : 1≤(n:ℝ)+2)
    have j1 : 1≤J n := (one_le_pow₀ (n:=2) v.1.2).trans (le_add_of_nonneg_right logs)
    exact (show 0<(n:ℝ) ∧ 1≤d n ∧ 0<K n ∧ 1≤J n from ⟨by exact_mod_cast v.2,v.1.2,kp,j1⟩))
  have kb : ∀ᶠ n in atTop,0<K n ∧ K n≤4*(d n)^2 := (coef.and pos).mono fun _ v => ⟨v.2.2.2.1,v.1.2⟩
  have p := (window_bridge_penalty_scale (C:=4) (by norm_num) dg sparse kb).2
  have large : Tendsto Ψ atTop atTop := by
    apply tendsto_atTop_mono' atTop _ p
    filter_upwards [pos] with n v
    exact div_le_self (sqrt_nonneg _) v.2.2.2
  have cut := physical_bridge_start_small lp (by norm_num : (0:ℝ)<4) dg sparse coef
  have good : ∀ᶠ n in atTop,0<h n ∧ n*(K n)^2*(h n)^3=Ψ n ∧ (d n)^2*h n≤1 ∧
      K n*h n≤1 := by
    filter_upwards [pos,cut.1.eventually (gt_mem_nhds zero_lt_one),cut.2.eventually (gt_mem_nhds zero_lt_one)] with n pn thin small
    obtain ⟨np,dlarge,kp,jlarge⟩ := pn
    have jp := zero_lt_one.trans_le jlarge
    have hp : 0<h n := div_pos (rpow_pos_of_pos (div_pos (mul_pos kp jp) np) _) kp
    have price := (physical_bridge_clock_identities np kp jp).2
    have id : K n*h n=θ n := by dsimp only [h]; field_simp
    exact ⟨hp,price,small.le,id.trans_le thin.le⟩
  refine ⟨good.mono (fun _ v => ⟨v.1,v.2.1,v.2.2.1⟩),large,?_,?_⟩
  · apply tendsto_atTop_mono' atTop _ large
    filter_upwards [good,pos] with n v pn
    rw [←v.2.1]
    have khn := mul_nonneg pn.2.2.1.le v.1.le
    have wh := pow_le_pow_left₀ khn v.2.2.2 2
    nlinarith only [mul_le_mul_of_nonneg_left wh (mul_nonneg pn.1.le v.1.le)]
  · apply tendsto_atTop_mono' atTop _ large
    filter_upwards [good,pos] with n v pn
    rw [←v.2.1]
    have non : 0≤(n:ℝ)*K n*(h n)^2 := mul_nonneg (mul_nonneg pn.1.le pn.2.2.1.le) (sq_nonneg _)
    nlinarith only [mul_le_mul_of_nonneg_left v.2.2.2 non,mul_le_mul_of_nonneg_right pn.2.1 non]
end GTAll.Prescribed
