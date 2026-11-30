import GTAll.PrescribedWindowMaximizer

namespace GTAll.Prescribed
open Filter Topology Real

/-- The width and the coefficient in the pointwise CLT follow from the
manuscript's positive-deficit hypotheses. A bounded exact seed coordinate
costs o(n) seeds, for every sequence of cardinalities. -/
theorem prescribed_gaussian_width {b K α : ℕ → ℝ} (bp : ∀ᶠ n in atTop,0<b n ∧ 0<K n)
    (smallB : Tendsto b atTop (𝓝 0)) (smallT : Tendsto (fun n => b n/K n) atTop (𝓝 0))
    (alphaRatio : Tendsto (fun n => α n/(b n^2/(2*K n))) atTop (𝓝 1))
    (strong : Tendsto (fun n : ℕ => n*b n^3/K n) atTop atTop) :
    let w (n : ℕ) := sqrt (n*(b n/K n))
    let Λ (n : ℕ) := (n:ℝ)*b n^3/K n
    Tendsto w atTop atTop ∧ Tendsto (fun n : ℕ => w n/n) atTop (𝓝 0) ∧
    Tendsto α atTop (𝓝 0) ∧ Tendsto (fun n : ℕ => n*α n/(w n*sqrt (Λ n))) atTop (𝓝 (1/2)) ∧
    (∀ (a : ℕ → ℕ) (X : ℝ), (∀ᶠ n : ℕ in atTop,|(a n-n*α n)/w n|≤X) →
      Tendsto (fun n : ℕ => (a n:ℝ)/n) atTop (𝓝 0)) := by
  intro w Λ
  have pos := bp.and (eventually_gt_atTop (0:ℕ))
  have ws : ∀ᶠ n in atTop,0<w n ∧ w n^2=(n:ℝ)*(b n/K n) ∧ sqrt (Λ n)=b n*w n := by
    filter_upwards [pos] with n h
    have np : 0<(n:ℝ) := by exact_mod_cast h.2
    have nt := mul_pos np (div_pos h.1.1 h.1.2)
    have wp : 0<w n := sqrt_pos.mpr nt
    have sq : w n^2=(n:ℝ)*(b n/K n) := sq_sqrt nt.le
    refine ⟨wp,sq,?_⟩
    rw [←sqrt_sq (mul_nonneg h.1.1.le wp.le),mul_pow,sq]
    congr 1; dsimp [Λ]; ring
  have wg : Tendsto w atTop atTop := by
    apply tendsto_atTop.2
    intro C
    filter_upwards [ws,bp,smallB.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),strong.eventually_ge_atTop ((max 0 C)^2)] with n s hp h1 high
    have high' : max 0 C≤sqrt (Λ n) := by
      calc max 0 C = sqrt ((max 0 C)^2) := (sqrt_sq (le_max_left _ _)).symm
           _ ≤ sqrt (Λ n) := sqrt_le_sqrt high
    rw [s.2.2] at high'
    exact (le_max_right 0 C).trans (high'.trans (mul_le_of_le_one_left s.1.le h1.le))
  have ni := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  have wsmall : Tendsto (fun n : ℕ => w n/n) atTop (𝓝 0) := by
    have hlim := (smallT.mul ni).sqrt
    rw [zero_mul,sqrt_zero] at hlim
    apply hlim.congr'
    filter_upwards [pos,ws] with n h s
    have np : 0<(n:ℝ) := by exact_mod_cast h.2
    change sqrt ((b n/K n)*(n:ℝ)⁻¹)=w n/n
    rw [←sqrt_sq (div_nonneg s.1.le np.le),div_pow,s.2.1]
    apply congrArg sqrt
    rw [pow_two,mul_div_mul_left _ _ np.ne']
    simp only [div_eq_mul_inv]
  have alim : Tendsto α atTop (𝓝 0) := by
    have a := ((smallB.mul smallT).div_const 2).mul alphaRatio
    simp only [zero_mul,zero_div] at a
    apply a.congr'
    filter_upwards [bp] with n h
    field_simp [h.1.ne',h.2.ne']; ring
  have ratio := alphaRatio.div_const 2
  have fin : Tendsto (fun n : ℕ => n*α n/(w n*sqrt (Λ n))) atTop (𝓝 (1/2)) := by
    apply ratio.congr'
    filter_upwards [pos,ws] with n h s
    have np : 0<(n:ℝ) := by exact_mod_cast h.2
    rw [s.2.2,show w n*(b n*w n)=b n*(w n)^2 by ring,s.2.1]
    field_simp [h.1.1.ne',h.1.2.ne',np.ne']; ring
  refine ⟨wg,wsmall,alim,fin,?_⟩
  intro a X coords
  have bound := wsmall.const_mul X
  rw [mul_zero] at bound
  have gap : Tendsto (fun n : ℕ => (a n:ℝ)/n-α n) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    apply squeeze_zero' (.of_forall fun n => abs_nonneg _) _ bound
    filter_upwards [coords,ws,pos] with n h s hn
    have np : 0<(n:ℝ) := by exact_mod_cast hn.2
    rw [abs_div,abs_of_pos s.1,div_le_iff₀ s.1] at h
    calc |(a n:ℝ)/n-α n|=|(a n:ℝ)-n*α n|/n := by rw [←abs_of_pos np,←abs_div]; congr 1; field_simp
         _ ≤ X*(w n/n) := (div_le_div_of_nonneg_right h np.le).trans_eq (by ring)
  have ans := gap.add alim
  simpa only [sub_add_cancel,zero_add] using ans

end GTAll.Prescribed
