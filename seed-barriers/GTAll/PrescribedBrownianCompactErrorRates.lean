import GTAll.PrescribedBrownianUnits
namespace GTAll.Prescribed
open Filter Topology Real

/-- On any fixed compact Brownian clock interval, the stopped free
and centered residual probability prices and the worst exact-seed
composition error all vanish. Their common height is d times the
printed Brownian seed unit. -/
theorem compact_brownian_physical_error_rates (d A : ℕ → ℝ) {k C R X e : ℝ}
    (kp : 0<k) (ep : 0<e) (dg : Tendsto d atTop atTop)
    (sparse : Tendsto (fun n : ℕ => (d n)^4/n) atTop (𝓝 0))
    (coef : ∀ᶠ n in atTop,k*(d n)^2≤A n ∧ A n≤4*(d n)^2) :
    let a (n : ℕ) := brownianSeedUnit n (A n)
    let u (n : ℕ) := brownianClockUnit n (A n)
    let r n := R*u n
    let σ n := d n*a n
    Tendsto (fun n : ℕ => ((n:ℝ)*d n*r n+1)/(e*σ n)^2) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => 1024*n*(d n+(d n)^4*r n)*r n/(e*σ n)^2) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => 2*X*a n*(C*sqrt (d n)+6*d n*r n+4*(d n)^3*(r n)^2)/σ n) atTop (𝓝 0) := by
  intro a u r σ
  have sc := brownian_scales kp dg sparse coef
  have di := (tendsto_inv_atTop_zero (𝕜:=ℝ)).comp dg
  have ai := (tendsto_inv_atTop_zero (𝕜:=ℝ)).comp sc.1
  have roots : Tendsto (fun n => sqrt (d n)) atTop atTop := tendsto_atTop.mpr (fun b =>
    (dg.eventually_ge_atTop (b^2)).mono (fun _ h => Real.le_sqrt_of_sq_le h))
  have si := (tendsto_inv_atTop_zero (𝕜:=ℝ)).comp roots
  have sx : ∀ᶠ n in atTop,0<d n ∧ 0<a n ∧ 0<u n ∧ (n:ℝ)*u n=(a n)^2 ∧ A n*u n=1/a n := by
    filter_upwards [coef,dg.eventually_gt_atTop 0,eventually_gt_atTop (0:ℕ)] with n z dp np
    have unit := brownian_units (show 0<(n:ℝ) by exact_mod_cast np) ((mul_pos kp (sq_pos_of_pos dp)).trans_le z.1)
    exact ⟨dp,unit.1,unit.2.1,unit.2.2.2.1,unit.2.2.1⟩
  have ddu : Tendsto (fun n => (d n)^2*u n) atTop (𝓝 0) := by
    apply squeeze_zero' (sx.mono (fun _ h => mul_nonneg (sq_nonneg _) h.2.2.1.le)) _
      (show Tendsto (fun n => (a n)⁻¹/k) atTop (𝓝 0) by simpa using ai.div_const k)
    filter_upwards [coef,sx] with n z h
    apply (le_div_iff₀ kp).mpr
    have v := mul_le_mul_of_nonneg_right z.1 h.2.2.1.le
    rw [h.2.2.2.2,one_div] at v
    linarith only [v]
  have first := ((di.const_mul R).add ((di.mul ai).pow 2)).div_const (e^2)
  have second := ((di.const_mul R).add (ddu.const_mul (R^2))).const_mul (1024/e^2)
  have seed := (((si.const_mul C).add (sc.2.2.1.const_mul (6*R))).add
    ((sc.2.2.2.pow 2).const_mul (4*R^2))).const_mul (2*X)
  simp only [mul_zero,zero_mul,add_zero,zero_div,zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true] at first second seed
  norm_num at first second seed
  refine ⟨first.congr' ?_,second.congr' ?_,seed.congr' ?_⟩
  · filter_upwards [sx] with n h
    dsimp only [r,σ,Function.comp_apply]
    try change (R*(d n)⁻¹+((d n)⁻¹*(a n)⁻¹)^2)/e^2 = ((n:ℝ)*d n*(R*u n)+1)/(e*(d n*a n))^2
    try change 1024/e^2*(R*(d n)⁻¹+R^2*((d n)^2*u n))=1024*n*(d n+(d n)^4*(R*u n))*(R*u n)/(e*(d n*a n))^2
    rw [show (n:ℝ)=(a n)^2/u n from (eq_div_iff h.2.2.1.ne').mpr h.2.2.2.1]
    field_simp [h.1.ne',h.2.1.ne',h.2.2.1.ne',ep.ne']; ring
  · filter_upwards [sx] with n h
    dsimp only [r,σ,Function.comp_apply]
    try change (R*(d n)⁻¹+((d n)⁻¹*(a n)⁻¹)^2)/e^2 = ((n:ℝ)*d n*(R*u n)+1)/(e*(d n*a n))^2
    try change 1024/e^2*(R*(d n)⁻¹+R^2*((d n)^2*u n))=1024*n*(d n+(d n)^4*(R*u n))*(R*u n)/(e*(d n*a n))^2
    rw [show (n:ℝ)=(a n)^2/u n from (eq_div_iff h.2.2.1.ne').mpr h.2.2.2.1]
    field_simp [h.1.ne',h.2.1.ne',h.2.2.1.ne',ep.ne']; ring
  · filter_upwards [sx] with n h
    dsimp only [r,σ,Function.comp_apply]
    have sq := sq_sqrt h.1.le
    have sp := sqrt_pos.mpr h.1
    generalize he : sqrt (d n)=v at *
    rw [←sq]
    field_simp [h.2.1.ne',sp.ne']; ring
end GTAll.Prescribed
