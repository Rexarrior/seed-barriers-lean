import GTAll.DeadlineUniformRanks

namespace GTAll.Service
open Finset Filter Topology Real GTAll.Quenched

/-- Once the common curvature and location constants are fixed, all of the
deterministic physical clock inequalities hold eventually at one index for
every stationary curve. Uses the actual integer sum defining the deadline. -/
theorem deadline_uniform_clock_payments {d : ℕ → ℝ} {B J Z c C A : ℝ}
    (Bp : 0<B) (Jp : 3≤J) (zp : 0<Z) (cp : 0<c) (Cp : 0<C) (An : 0≤A)
    (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop,∀ (F : ℝ) (ψ : ℕ → ℝ),
      let ℓ := log n
      let H := B*n/(d n)^4
      let Δ := H/ℓ^2
      let l := ⌊F-(J+1)*Δ⌋₊
      let b := ⌊F-J*Δ⌋₊
      let u := ⌈F-(J-1)*Δ⌉₊
      let τ := ∑ i∈range b,(ψ i)⁻¹
      let a := A*(H/ℓ^5)
      let m := c*H/ℓ^4
      let U := ℓ^6/(3*c^2*H)
      let e := ℓ^2/(4*C*(J+2)^2)
      H/Z≤F → F≤H →
      (∀ i : ℕ,(i:ℝ)<F → c*(F-i)^2/H≤ψ i ∧ ψ i≤C*(F-i)^2/H) →
      l≤u ∧ 0<u ∧ (u:ℝ)<F ∧ 2*a≤m ∧
      (∀ i<u,m≤ψ i) ∧ prefixSum u l (fun i => ((ψ i)⁻¹)^2)≤U ∧ prefixSum u u (fun i => ((ψ i)⁻¹)^2)≤U ∧
      prefixSum u l (fun i => (ψ i)⁻¹)+(e+2*a*U)≤τ ∧ τ≤prefixSum u u (fun i => (ψ i)⁻¹)-(e+2*a*U) := by
  let K := 3*c^2/(8*C*(J+2)^2)
  have jp : 0<J+2 := by linarith only [Jp]
  have kp : 0<K := by dsimp [K]; positivity
  have ns : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have lg := tendsto_log_atTop.comp ns
  have growth := deadline_uniform_growth (2/B) (by positivity) pos lower upper
  have ranks := deadline_uniform_observer_ranks (K₀:=B+1) (C:=1) (qmin:=1) Bp Jp
    (by linarith) zp zero_lt_one zero_lt_one pos lower upper
  filter_upwards [ns.eventually_gt_atTop 1,pos,growth,ranks,lg.eventually_ge_atTop (2*A/c),
    lg.eventually_ge_atTop (A/K)] with n nn dp grow obs wide₁ wide₂
  have np := zero_lt_one.trans nn
  have lp := log_pos nn
  have Hp : 0<B*n/(d n)^4 := by positivity
  have pay₁ := (div_le_iff₀ cp).mp wide₁
  have pay₂ := (div_le_iff₀ kp).mp wide₂
  have ww := mul_le_mul_of_nonneg_left grow.2.2.2.2.2.2.1 Bp.le
  have width : 2≤(B*n/(d n)^4)/(log n)^2 := by
    convert ww using 1 <;> field_simp
  intro F ψ
  dsimp only
  intro loc top curve
  have non := (obs 1 F le_rfl le_rfl loc top).1
  exact centered_clock_budgets Hp lp cp Cp Jp An width non ψ curve (pay₁.trans_eq (mul_comm _ c)) (pay₂.trans_eq (mul_comm _ K))

end GTAll.Service
