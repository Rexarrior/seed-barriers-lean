import GTAll.PrescribedWindowEndpointTolerance
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace GTAll.Prescribed
open Filter Topology Real

/-- The exact intermediate scale absorbs simplicity conditioning when d⁴/n
vanishes. This uses the original J = d²+log(n+2), including its logarithm. -/
theorem window_bridge_penalty_scale {d K : ℕ → ℝ} {C : ℝ} (Cp : 0<C)
    (dg : Tendsto d atTop atTop) (sparse : Tendsto (fun n : ℕ => (d n)^4/n) atTop (𝓝 0))
    (kb : ∀ᶠ n in atTop,0<K n ∧ K n≤C*(d n)^2) :
    let J (n : ℕ) := (d n)^2+log ((n:ℝ)+2)
    let ξ (n : ℕ) := K n*J n/n
    let Ψ (n : ℕ) := sqrt (n*J n/K n)
    Tendsto ξ atTop (𝓝 0) ∧ Tendsto (fun n => Ψ n/J n) atTop atTop := by
  intro J ξ Ψ
  have ns : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have shifted : Tendsto (fun n : ℕ => (n:ℝ)+2) atTop atTop := tendsto_atTop_add_const_right _ 2 ns
  have inv := (tendsto_inv_atTop_zero (𝕜:=ℝ)).comp ns
  have logCost := ((isLittleO_log_rpow_rpow_atTop (2:ℝ) (by norm_num : (0:ℝ)<1)).comp_tendsto shifted).tendsto_div_nhds_zero
  have raw : Tendsto (fun n : ℕ => (log ((n:ℝ)+2))^2/((n:ℝ)+2)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,rpow_two,rpow_one] using logCost
  have ratio := (tendsto_const_nhds (x:=(1:ℝ))).add (inv.const_mul 2)
  simp only [mul_zero,add_zero] at ratio
  have lp : Tendsto (fun n : ℕ => (log ((n:ℝ)+2))^2/n) atTop (𝓝 0) := by
    have product := raw.mul ratio
    rw [zero_mul] at product
    apply product.congr'
    filter_upwards [ns.eventually_gt_atTop 0] with n np
    change (log ((n:ℝ)+2))^2/((n:ℝ)+2)*(1+2*(n:ℝ)⁻¹)=_
    field_simp [np.ne',show (n:ℝ)+2≠0 by positivity]
  have logpos (n : ℕ) : 0≤log ((n:ℝ)+2) := log_nonneg (by linarith only [Nat.cast_nonneg (α:=ℝ) n])
  have pos : ∀ᶠ n : ℕ in atTop,0<(n:ℝ) ∧ 0<J n ∧ 0<K n ∧ K n≤C*(d n)^2 := by
    filter_upwards [ns.eventually_gt_atTop 0,dg.eventually_gt_atTop 0,kb] with n np dp k
    exact ⟨np,add_pos_of_pos_of_nonneg (sq_pos_of_pos dp) (logpos n),k⟩
  have upper := ((sparse.const_mul 2).add lp).const_mul C
  simp only [mul_zero,zero_add] at upper
  have tiny : Tendsto ξ atTop (𝓝 0) := by
    apply squeeze_zero' (pos.mono fun n h => div_nonneg (mul_nonneg h.2.2.1.le h.2.1.le) h.1.le) _ upper
    filter_upwards [pos] with n h
    have cost := mul_le_mul_of_nonneg_right h.2.2.2 h.2.1.le
    have cross := sq_nonneg ((d n)^2-log ((n:ℝ)+2))
    have paid : (d n)^2*J n≤2*(d n)^4+(log ((n:ℝ)+2))^2 := by
      dsimp only [J]
      nlinarith only [cross,sq_nonneg (log ((n:ℝ)+2))]
    change K n*J n/n≤C*(2*((d n)^4/n)+(log ((n:ℝ)+2))^2/n)
    rw [show C*(2*((d n)^4/n)+(log ((n:ℝ)+2))^2/n)=(C*(2*(d n)^4+(log ((n:ℝ)+2))^2))/n by ring]
    rw [mul_assoc] at cost
    exact div_le_div_of_nonneg_right (cost.trans (mul_le_mul_of_nonneg_left paid Cp.le)) h.1.le
  refine ⟨tiny,tendsto_atTop.mpr ?_⟩
  intro y
  let Y := max 1 y
  have yp : 0<Y := zero_lt_one.trans_le (le_max_left _ _)
  filter_upwards [pos,tiny.eventually (gt_mem_nhds (show 0<1/Y^2 by positivity))] with n h small
  change K n*J n/n<1/Y^2 at small
  have cheap := (div_lt_div_iff₀ h.1 (sq_pos_of_pos yp)).mp small
  have s : (Y*J n)^2≤n*J n/K n := by
    apply (le_div_iff₀ h.2.2.1).mpr
    nlinarith only [mul_le_mul_of_nonneg_right cheap.le h.2.1.le]
  have root := sqrt_le_sqrt s
  rw [sqrt_sq (mul_nonneg yp.le h.2.1.le)] at root
  exact (le_max_right 1 y).trans ((le_div_iff₀ h.2.1).mpr root)

/-- The two separate exponential errors of (pw-late) vanish after paying
the original simplicity cost, with no condition on the speed of Λ. -/
theorem original_late_payment {d K : ℕ → ℝ} {C : ℝ} (Cp : 0<C)
    (dg : Tendsto d atTop atTop) (sparse : Tendsto (fun n : ℕ => (d n)^4/n) atTop (𝓝 0))
    (kb : ∀ᶠ n in atTop,1≤K n ∧ K n≤C*(d n)^2)
    {c A Cs : ℝ} (cp : 0<c) (an : 0≤A) (cs : 0≤Cs) :
    let J (n : ℕ) := (d n)^2+log ((n:ℝ)+2)
    let Ψ (n : ℕ) := sqrt (n*J n/K n)
    Tendsto (fun n : ℕ => exp (Cs*(d n)^2)*(A*n^2*exp (-c*Ψ n)+A*d n*exp (-c*n))) atTop (𝓝 0) := by
  intro J Ψ
  have ns : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have limits := window_bridge_penalty_scale Cp dg sparse (kb.mono fun n h => ⟨zero_lt_one.trans_le h.1,h.2⟩)
  have grow : Tendsto (fun n => (d n)^2) atTop atTop := (tendsto_pow_atTop (by decide : 2≠0)).comp dg
  have dec := (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp grow)).const_mul (2*A)
  rw [mul_zero] at dec
  apply squeeze_zero' ((dg.eventually_ge_atTop 0).mono fun n h => by positivity) _ dec
  filter_upwards [ns.eventually_ge_atTop 1,dg.eventually_ge_atTop 1,kb,
    limits.1.eventually (gt_mem_nhds zero_lt_one),limits.2.eventually_ge_atTop ((Cs+3)/c)] with n n1 d1 Kb ξsmall big
  have np := zero_lt_one.trans_le n1
  have dp := zero_lt_one.trans_le d1
  have kpos := zero_lt_one.trans_le Kb.1
  have ln := log_nonneg (le_trans n1 (by linarith : (n:ℝ)≤n+2))
  have ll : log (n:ℝ)≤log ((n:ℝ)+2) := log_le_log np (by linarith)
  have d2 : (d n)^2≤J n := le_add_of_nonneg_right ln
  have lJ : log (n:ℝ)≤J n := ll.trans (le_add_of_nonneg_left (sq_nonneg _))
  have jp := (sq_pos_of_pos dp).trans_le d2
  have jn : J n≤n := by
    change K n*J n/n<1 at ξsmall
    have u := (div_lt_iff₀ np).mp ξsmall
    linarith only [u,mul_le_mul_of_nonneg_right Kb.1 jp.le]
  have psi : Ψ n≤n := by
    apply (sqrt_le_iff).mpr ⟨np.le,?_⟩
    apply (div_le_iff₀ kpos).mpr
    nlinarith only [mul_le_mul_of_nonneg_left jn np.le,mul_le_mul_of_nonneg_left Kb.1 (sq_nonneg (n:ℝ))]
  have budget : (Cs+3)*J n≤c*Ψ n := by
    change (Cs+3)/c≤Ψ n/J n at big
    have b := (le_div_iff₀ jp).mp big
    rw [div_mul_eq_mul_div] at b
    linarith only [(div_le_iff₀ cp).mp b]
  have bound : (n:ℝ)^2*exp (Cs*(d n)^2-c*Ψ n)≤exp (-(d n)^2) := by
    rw [show (n:ℝ)^2=exp (log n+log n) by rw [exp_add,exp_log np]; ring,←exp_add]
    apply exp_le_exp.mpr
    linarith only [budget,mul_le_mul_of_nonneg_left d2 cs,lJ,d2]
  have dn : d n≤(n:ℝ)^2 := by
    have dn' : d n≤n := (by nlinarith only [mul_nonneg dp.le (sub_nonneg.mpr d1)] : d n≤(d n)^2).trans (d2.trans jn)
    exact dn'.trans (by nlinarith only [mul_nonneg np.le (sub_nonneg.mpr n1)])
  have other : d n*exp (Cs*(d n)^2-c*n)≤exp (-(d n)^2) := (mul_le_mul dn (exp_le_exp.mpr
    (by linarith only [mul_le_mul_of_nonneg_left psi cp.le])) (exp_nonneg _) (sq_nonneg _)).trans bound
  change exp (Cs*(d n)^2)*(A*(n:ℝ)^2*exp (-c*Ψ n)+A*d n*exp (-c*n))≤2*A*exp (-(d n)^2)
  rw [mul_add]
  rw [show exp (Cs*(d n)^2)*(A*(n:ℝ)^2*exp (-c*Ψ n))=A*((n:ℝ)^2*exp (Cs*(d n)^2-c*Ψ n)) by rw [sub_eq_add_neg,exp_add]; ring,
    show exp (Cs*(d n)^2)*(A*d n*exp (-c*n))=A*(d n*exp (Cs*(d n)^2-c*n)) by rw [sub_eq_add_neg,exp_add]; ring]
  linarith only [mul_le_mul_of_nonneg_left bound an,mul_le_mul_of_nonneg_left other an]
end GTAll.Prescribed
