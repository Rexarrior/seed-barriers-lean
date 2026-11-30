import GTAll.AnnealedRoundedShift

namespace GTAll.ERCenter
open Filter Topology Real

/-- The scalar passage from the rounded reference variance to the variance at
the shifted integer seed budget. In particular q₂ may oscillate. -/
theorem center_variance_limit {C Q w q s d : ℕ → ℝ} {c x : ℝ}
    (cp : 0<c) (data : ∀ᶠ n in atTop,0<C n ∧ 0<w n ∧ 0≤Q n ∧ Q n<1 ∧
      0<s n ∧ w n^2=(n:ℝ)/(q n*d n^3))
    (small : Tendsto Q atTop (𝓝 0))
    (inverse : Tendsto (fun n : ℕ => (w n)⁻¹) atTop (𝓝 0))
    (ratio : Tendsto (fun n : ℕ => q n/s n) atTop (𝓝 1))
    (refVar : Tendsto (fun n : ℕ => (((n:ℝ)-(roundedSeeds (C n):ℝ))*Q n/(1-Q n))/
      (n*(c/(s n*d n^3)))) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => ((n:ℝ)-(⌊C n+x*w n⌋₊:ℝ))*Q n*(1-Q n)/w n^2) atTop (𝓝 c) := by
  let a n : ℝ := roundedSeeds (C n)
  let k n : ℝ := ⌊C n+x*w n⌋₊
  let E n := (a n-k n)*Q n*(1-Q n)/w n^2
  let R (n : ℕ) := ((n-a n)*Q n/(1-Q n))/(n*(c/(s n*d n^3)))
  have r : Tendsto R atTop (𝓝 1) := refVar
  have v : Tendsto (fun n : ℕ => 1-Q n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub small
  have lim : Tendsto (fun n : ℕ => R n*(c*(q n/s n))*(1-Q n)^2) atTop (𝓝 c) := by
    simpa using (r.mul ((tendsto_const_nhds (x:=c)).mul ratio)).mul (v.pow 2)
  have price : Tendsto (fun n : ℕ => (|x|+2/w n)/w n) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,add_zero] using
      ((tendsto_const_nhds (x:=|x|)).add ((tendsto_const_nhds (x:=(2:ℝ))).mul inverse)).mul inverse
  have err : Tendsto E atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) _ price
    filter_upwards [data] with n h
    exact shifted_variance_error h.2.1 h.2.2.1 h.2.2.2.1.le x
      (actual_rounded_budget_difference h.1.le h.2.1.le x)
  have total := lim.add err
  rw [add_zero] at total
  refine total.congr' ?_
  filter_upwards [data,eventually_gt_atTop (0:ℕ)] with n h hn
  have f := shifted_variance_identity (k:=k n) (a:=a n) (q:=q n) (d:=d n)
    (by exact_mod_cast hn : 0<(n:ℝ)) h.2.2.2.2.1 cp h.2.2.2.1
  simpa only [R,E,←h.2.2.2.2.2,mul_div_assoc] using f.symm

end GTAll.ERCenter
