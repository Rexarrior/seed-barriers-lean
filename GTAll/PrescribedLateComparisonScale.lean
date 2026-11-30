import GTAll.PrescribedWindowLatePayment
import GTAll.PrescribedBrownianUnits
namespace GTAll.Prescribed
open Filter Topology Real

/-- Exact algebra of the intermediate comparison horizon, including the
sixth root in its definition and the Brownian clock normalization. -/
theorem physical_bridge_clock_identities {n K J : ℝ} (np : 0<n) (kp : 0<K) (jp : 0<J) :
    let ξ := K*J/n
    let θ := ξ^((6:ℝ)⁻¹)
    let h := θ/K
    let u := brownianClockUnit n K
    (h/u)^3=n*K^2*h^3 ∧ n*K^2*h^3=sqrt (n*J/K) := by
  intro ξ θ h u
  have xp : 0<ξ := div_pos (mul_pos kp jp) np
  have tp : 0<θ := rpow_pos_of_pos xp _
  have hp : 0<h := div_pos tp kp
  have theta : θ^6=ξ := rpow_inv_natCast_pow xp.le (by decide : 6≠0)
  obtain ⟨_,up,_,_,_,_,unit⟩ := brownian_units np kp
  change n*K^2*u^3=1 at unit
  constructor
  · rw [div_pow,div_eq_iff (pow_ne_zero _ up.ne')]
    rw [show n*K^2*h^3*u^3=(n*K^2*u^3)*h^3 by ring,unit,one_mul]
  · apply (sq_eq_sq₀ (by positivity) (sqrt_nonneg _)).mp
    rw [sq_sqrt (by positivity : 0≤n*J/K)]
    calc (n*K^2*h^3)^2 = n^2*θ^6/K^2 := by dsimp only [h]; field_simp [kp.ne']; ring
         _ = n*J/K := by rw [theta]; dsimp only [ξ]; field_simp [np.ne',kp.ne']; ring

/-- Under the original sparse regime and K comparable to d² the actual
sixth-root start is negligible on the d² time scale. This is uniform in
the speed of convergence of the positive branching deficit. -/
theorem physical_bridge_start_small {d K : ℕ → ℝ} {lo hi : ℝ} (lp : 0<lo) (high : 0<hi)
    (dg : Tendsto d atTop atTop) (sparse : Tendsto (fun n : ℕ => (d n)^4/n) atTop (𝓝 0))
    (coef : ∀ᶠ n in atTop,lo*(d n)^2≤K n ∧ K n≤hi*(d n)^2) :
    let J (n : ℕ) := (d n)^2+log ((n:ℝ)+2)
    let θ (n : ℕ) := (K n*J n/n)^((6:ℝ)⁻¹)
    let h n := θ n/K n
    Tendsto θ atTop (𝓝 0) ∧ Tendsto (fun n => (d n)^2*h n) atTop (𝓝 0) := by
  intro J θ h
  have dp := dg.eventually_gt_atTop 0
  have kp : ∀ᶠ n in atTop,0<K n ∧ K n≤hi*(d n)^2 := by
    filter_upwards [coef,dp] with n k dpos
    exact ⟨(mul_pos lp (sq_pos_of_pos dpos)).trans_le k.1,k.2⟩
  have x := (window_bridge_penalty_scale high dg sparse kp).1
  have y := x.rpow_const (p:=(6:ℝ)⁻¹) (Or.inr (by norm_num))
  rw [zero_rpow (by norm_num)] at y
  change Tendsto θ atTop (𝓝 0) at y
  have z := y.div_const lo
  rw [zero_div] at z
  have logs (n : ℕ) : 0≤log ((n:ℝ)+2) := log_nonneg (by linarith only [Nat.cast_nonneg (α:=ℝ) n])
  have tn : ∀ᶠ n in atTop,0≤θ n := kp.mono fun n k => rpow_nonneg
    (div_nonneg (mul_nonneg k.1.le (add_nonneg (sq_nonneg _) (logs n))) (Nat.cast_nonneg _)) _
  refine ⟨y,squeeze_zero' ?_ ?_ z⟩
  · filter_upwards [kp,tn] with n k theta
    exact mul_nonneg (sq_nonneg _) (div_nonneg theta k.1.le)
  · filter_upwards [kp,coef,tn] with n k comp theta
    dsimp only [h]
    rw [←mul_div_assoc]
    apply (div_le_div_iff₀ k.1 lp).mpr
    nlinarith only [mul_le_mul_of_nonneg_right comp.1 theta]

end GTAll.Prescribed
