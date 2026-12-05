import GTAll.PrescribedWindowGaussianScales

namespace GTAll.Prescribed
open Real Filter Topology

/-- The center in seed units diverges even when Λ grows arbitrarily slowly.
The statement uses the exact barrier equivalent in the verified width lemma. -/
theorem gaussian_center_in_seed_units {C w Λ : ℕ → ℝ}
    (positive : ∀ᶠ n in atTop,0<w n) (grow : Tendsto Λ atTop atTop)
    (ratio : Tendsto (fun n => C n/(w n*sqrt (Λ n))) atTop (𝓝 (1/2))) :
    Tendsto (fun n => C n/w n) atTop atTop := by
  apply tendsto_atTop.mpr
  intro x
  let a := max 1 x
  have ap : 0<a := zero_lt_one.trans_le (le_max_left _ _)
  filter_upwards [positive,grow.eventually_ge_atTop ((4*a)^2),ratio.eventually (lt_mem_nhds (by norm_num : (1/4:ℝ)<1/2))] with n wp high h
  have size : 4*a≤sqrt (Λ n) := by simpa only [sqrt_sq (by positivity : 0≤4*a)] using sqrt_le_sqrt high
  have root : 0<sqrt (Λ n) := (by positivity : 0<4*a).trans_le size
  apply (le_max_right 1 x).trans
  apply (le_div_iff₀ wp).mpr
  have ln := (lt_div_iff₀ (mul_pos wp root)).mp h
  linarith only [ln,mul_le_mul_of_nonneg_left size wp.le]

/-- The exact floor at a fixed prescribed seed cut is eventually positive
and at most n, and the rounding error vanishes in units w. -/
theorem gaussian_rounded_budgets (C w : ℕ → ℝ) (wg : Tendsto w atTop atTop)
    (ratio : Tendsto (fun n => C n/w n) atTop atTop)
    (smallC : Tendsto (fun n : ℕ => C n/n) atTop (𝓝 0))
    (smallW : Tendsto (fun n : ℕ => w n/n) atTop (𝓝 0)) (x : ℝ) :
    let a n := ⌊C n+x*w n⌋₊
    (∀ᶠ n in atTop,0<a n ∧ a n≤n) ∧
      Tendsto (fun n => ((a n:ℝ)-C n)/w n) atTop (𝓝 x) := by
  intro a
  let y n := C n+x*w n
  have yn : Tendsto (fun n : ℕ => y n/n) atTop (𝓝 0) := by
    have s := smallC.add (smallW.const_mul x)
    simp only [mul_zero,zero_add] at s
    exact s.congr' (.of_forall fun n => by dsimp only [y]; ring)
  have env : ∀ᶠ n in atTop,0<w n ∧ 1≤y n ∧ y n≤n := by
    filter_upwards [wg.eventually_ge_atTop 1,ratio.eventually_ge_atTop (1-x),
      yn.eventually (gt_mem_nhds zero_lt_one),eventually_gt_atTop (0:ℕ)] with n w1 h s np
    have wp := zero_lt_one.trans_le w1
    have lo := (le_div_iff₀ wp).mp h
    have nr : 0<(n:ℝ) := by exact_mod_cast np
    exact ⟨wp,by dsimp [y]; linarith only [w1,lo],by linarith only [(div_lt_iff₀ nr).mp s]⟩
  constructor
  · filter_upwards [env] with n h
    refine ⟨Nat.floor_pos.mpr h.2.1,?_⟩
    exact (Nat.floor_mono h.2.2).trans_eq (by simp)
  · apply tendsto_iff_dist_tendsto_zero.mpr
    simp only [Real.dist_eq]
    apply squeeze_zero' (.of_forall fun n => abs_nonneg _) _ ((tendsto_inv_atTop_zero (𝕜:=ℝ)).comp wg)
    filter_upwards [env] with n h
    have under : (a n:ℝ)≤y n := Nat.floor_le (zero_le_one.trans h.2.1)
    have over : y n<(a n:ℝ)+1 := Nat.lt_floor_add_one _
    change |((a n:ℝ)-C n)/w n-x|≤(w n)⁻¹
    rw [show ((a n:ℝ)-C n)/w n-x=((a n:ℝ)-y n)/w n by dsimp [y]; field_simp [h.1.ne']; ring,
      abs_div,abs_of_pos h.1,abs_of_nonpos (sub_nonpos.mpr under),inv_eq_one_div,div_le_div_iff_of_pos_right h.1]
    linarith only [over]

end GTAll.Prescribed
