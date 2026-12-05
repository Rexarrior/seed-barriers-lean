import GTAll.PrescribedWindowGaussianScales
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace GTAll.Prescribed
open Filter Topology Real

/-- The precise tolerance chosen for the endpoint counts tends to zero,
and absorbs the true simplicity penalty in both prescribed windows. -/
theorem prescribed_endpoint_tolerance {d : ℕ → ℝ} (dg : Tendsto d atTop atTop)
    (sparse : Tendsto (fun n : ℕ => (d n)^4/n) atTop (𝓝 0)) :
    let J (n : ℕ) := (d n)^2+log ((n:ℝ)+2)
    let e (n : ℕ) := (J n/n)^(1/4:ℝ)
    Tendsto e atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => 2*exp (96*(d n)^2-2*n*(e n)^2)) atTop (𝓝 0) := by
  intro J e
  have ns : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have shifted : Tendsto (fun n : ℕ => (n:ℝ)+2) atTop atTop := tendsto_atTop_add_const_right _ 2 ns
  have inv := (tendsto_inv_atTop_zero (𝕜:=ℝ)).comp ns
  have logs := (isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp shifted
  have ratios := (tendsto_const_nhds (x:=(1:ℝ))).add (inv.const_mul 2)
  simp only [mul_zero,add_zero] at ratios
  have loglim : Tendsto (fun n : ℕ => log ((n:ℝ)+2)/n) atTop (𝓝 0) := by
    have T := logs.mul ratios
    rw [zero_mul] at T
    apply T.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n np
    have nr : (0:ℝ)<n := by exact_mod_cast np
    change log ((n:ℝ)+2)/((n:ℝ)+2)*(1+2*(n:ℝ)⁻¹)=_
    field_simp [nr.ne',show (n:ℝ)+2≠0 by positivity]
  have dsmall : Tendsto (fun n : ℕ => (d n)^2/n) atTop (𝓝 0) := by
    apply squeeze_zero' (.of_forall fun n => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) _ sparse
    filter_upwards [dg.eventually_ge_atTop 1] with n d1
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact pow_le_pow_right₀ d1 (by decide : 2≤4)
  have tiny : Tendsto (fun n : ℕ => J n/n) atTop (𝓝 0) := by
    simpa only [J,add_div,zero_add] using dsmall.add loglim
  have elim := tiny.rpow_const (p:=1/4) (Or.inr (by norm_num))
  rw [zero_rpow (by norm_num)] at elim
  refine ⟨elim,?_⟩
  let s n := sqrt (J n/n)
  have slim : Tendsto s atTop (𝓝 0) := by simpa only [sqrt_zero] using tiny.sqrt
  have posJ (n : ℕ) : (d n)^2≤J n := le_add_of_nonneg_right (log_nonneg (by linarith only [Nat.cast_nonneg (α:=ℝ) n] : 1≤(n:ℝ)+2))
  have big : Tendsto (fun n : ℕ => (d n)^2) atTop atTop := (tendsto_pow_atTop (by decide : 2≠0)).comp dg
  have cost := (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp big)).const_mul 2
  rw [mul_zero] at cost
  apply squeeze_zero' (.of_forall fun _ => by positivity) _ cost
  filter_upwards [slim.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/97)),eventually_gt_atTop (0:ℕ)] with n small np
  have nr : 0<(n:ℝ) := by exact_mod_cast np
  have nn : 0≤J n/n := div_nonneg ((sq_nonneg _).trans (posJ n)) nr.le
  have id : (e n)^2=s n := by
    dsimp only [e,s]
    rw [←rpow_mul_natCast nn,sqrt_eq_rpow]; norm_num
  have sq : (s n)^2=J n/n := sq_sqrt nn
  have Jid : (s n)^2*n=J n := (eq_div_iff nr.ne').mp sq
  have pay := mul_le_mul_of_nonneg_left small.le (show 0≤(n:ℝ)*s n from mul_nonneg nr.le (sqrt_nonneg _))
  rw [id]; apply mul_le_mul_of_nonneg_left _ (by norm_num : 0≤(2:ℝ))
  apply exp_le_exp.mpr
  change 96*(d n)^2-2*n*s n≤ -(d n)^2
  have cap : 97*(d n)^2≤(n:ℝ)*s n := calc
    97*(d n)^2 ≤ 97*J n := mul_le_mul_of_nonneg_left (posJ n) (by norm_num)
    _ = 97*((n:ℝ)*s n*s n) := by rw [←Jid]; ring
    _ ≤ (n:ℝ)*s n := by linarith only [pay]
  linarith only [cap,sq_nonneg (d n)]

end GTAll.Prescribed
