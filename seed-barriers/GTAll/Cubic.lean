import GTAll.Center
import Mathlib.Data.Real.Sqrt

namespace GTAll
/-- The limiting cubic on x ≥ 0, with signed K. A strict global maximum,
    its positive curvature D, the value identity and its positivity. -/
theorem cubic_profile (B K L : ℝ) (hB : 0 < B) (hL : 0 < L) :
    let D := Real.sqrt (K^2+2*L*B)
    let s := (-K+D)/L
    let P (x : ℝ) := B*x-K*x^2/2-L*x^3/6
    0 < s ∧ 0 < D ∧ K+L*s = D ∧ B-K*s-L*s^2/2=0 ∧
    P s = K*s^2/2+L*s^3/3 ∧ 0 < P s ∧ (∀ x ≥ 0, x ≠ s → P x < P s) := by
  dsimp only
  set D := Real.sqrt (K^2+2*L*B)
  set s := (-K+D)/L
  have hn : 0 < K^2+2*L*B := by positivity
  have hD : 0 < D := Real.sqrt_pos.mpr hn
  have hD2 : D^2 = K^2+2*L*B := Real.sq_sqrt hn.le
  have hab : |K| < D := by
    apply (Real.lt_sqrt (abs_nonneg K)).mpr
    rw [sq_abs]
    linarith [mul_pos hL hB]
  have hs : 0 < s := div_pos (by linarith [le_abs_self K]) hL
  have rel : L*s = -K+D := by dsimp [s]; field_simp
  have ce : K+L*s = D := by linarith
  have eq : B-K*s-L*s^2/2=0 := by
    apply (mul_eq_zero.mp (show L*(B-K*s-L*s^2/2)=0 by
      nlinarith only [hD2,congrArg (fun x : ℝ => x^2) ce])).resolve_left hL.ne'
  have val : B*s-K*s^2/2-L*s^3/6 = K*s^2/2+L*s^3/3 := by
    nlinarith only [congrArg (· * s) eq]
  have maxP (x : ℝ) (hx : 0 ≤ x) (hne : x ≠ s) :
      B*x-K*x^2/2-L*x^3/6 < B*s-K*s^2/2-L*s^3/6 := by
    have eqp : (B*s-K*s^2/2-L*s^3/6)-(B*x-K*x^2/2-L*x^3/6) =
        (s-x)^2*(K+2*D+L*x)/6 := by
      rw [← ce]
      nlinarith only [congrArg (· * (s-x)) eq]
    have pf : 0 < K+2*D+L*x := by
      linarith [neg_abs_le K, mul_nonneg hL.le hx]
    have ps : 0 < (s-x)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne.symm)
    exact sub_pos.mp (eqp.symm ▸ (div_pos (mul_pos ps pf) (by norm_num)))
  exact ⟨hs,hD,ce,eq,val,by simpa using maxP 0 le_rfl hs.ne, maxP⟩

/-- Linear non-igniting response at all orders, derived barrier on 0 ≤ x < 1. -/
theorem linear_no_fold (d : ℝ) (hd : 1 ≤ d) :
    StrictMonoOn (barrier (fun z => (d-1)*z/d)) (Set.Ico 0 1) := by
  intro x hx y hy hxy
  have hd' : 0 < d := by linarith
  have pos (z : ℝ) (hz : z ∈ Set.Ico (0:ℝ) 1) : 0 < 1-(d-1)*z/d := by
    apply sub_pos.mpr
    apply (div_lt_one hd').mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hd) (sub_pos.mpr hz.2).le]
  unfold barrier
  rw [div_lt_div_iff₀ (pos x hx) (pos y hy)]
  field_simp
  apply (div_lt_div_iff_of_pos_right (mul_pos hd' hd')).mpr

  nlinarith only [mul_pos (sub_pos.mpr hxy) hd', mul_pos (sub_pos.mpr hxy) (sq_pos_of_pos hd')]

end GTAll
