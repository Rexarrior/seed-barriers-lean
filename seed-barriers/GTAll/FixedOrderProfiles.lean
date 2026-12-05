import GTAll.FixedOrderScale
import GTAll.FixedOrderPeak

namespace GTAll.FixedOrder
open Set

noncomputable def model (k : ℕ) (x : ℝ) := x-x^(k+2)/((k+2 : ℕ) : ℝ)
noncomputable def errorConst (k : ℕ) (T : ℝ) := 20*(cap k T)^2

theorem uniform_profiles {k : ℕ} {T r e b f M x : ℝ} {F : ℝ → ℝ}
    (h : Jet k (T*r) b f M F) (hr : 0 < r) (hb : 0 < b) (hb1 : b < 1)
    (he : 0 ≤ e) (he1 : e ≤ 1) (hrpow : f*r^(k+1) = (k+1).factorial*b)
    (hMe : M*r = e*f) (hsmall : 3*cap k T*r ≤ 1/2)
    (hx : x ∈ Icc 0 T) :
    1/2 ≤ 1-F (r*x) ∧
    |J F (T*r) (r*x)/b - (1-x^(k+1))| ≤ errorConst k T*(r+e) ∧
    |barrier F (r*x)/(b*r) - model k x| ≤ errorConst k T*(r+e) := by
  set U := cap k T
  have hT := hx.1.trans hx.2
  have hxr : 0 ≤ r*x := mul_nonneg hr.le hx.1
  have cT : T ≤ U := by dsimp [U,cap]; linarith [pow_nonneg hT (k+2),pow_nonneg hT (k+3)]
  have c1 : 1 ≤ U := by dsimp [U,cap]; linarith [pow_nonneg hT (k+2),pow_nonneg hT (k+3)]
  have c0 : 0 ≤ U := by linarith
  have c2 : U ≤ U^2 := by nlinarith only [mul_nonneg c0 (sub_nonneg.mpr c1)]
  have cx := hx.2.trans cT
  have cX : x^(k+2) ≤ U := by
    dsimp [U,cap]; linarith [pow_le_pow_left₀ hx.1 hx.2 (k+2),pow_nonneg hT (k+3)]
  have hm : (1:ℝ) ≤ (k+2 : ℕ) := by exact_mod_cast (show 1 ≤ k+2 by omega)
  let w := x^(k+2)/((k+2 : ℕ) : ℝ)
  have w0 : 0 ≤ w := div_nonneg (pow_nonneg hx.1 _) (by positivity)
  have wx : w ≤ x^(k+2) := div_le_self (pow_nonneg hx.1 _) hm
  have aw : |x-w| ≤ U := abs_le.mpr ⟨by linarith [hx.1],by linarith⟩
  obtain ⟨u,v,hF,hD,hu,hv⟩ := scaled_errors h hr hb he hrpow hMe hx
  have hFr : F (r*x) = (1-b)*(r*x)+b*r*w+u := by rw [hF]; dsimp [w]; ring
  have aF : |F (r*x)| ≤ 3*U*r := by
    rw [hFr]
    apply (abs_add_le _ _).trans
    rw [abs_of_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hb1.le) hxr)
      (mul_nonneg (mul_nonneg hb.le hr.le) w0))]
    have x1 := mul_le_mul_of_nonneg_left cx hr.le
    have w1 := mul_le_mul_of_nonneg_left (wx.trans cX) hr.le
    have u1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he1 (mul_nonneg hb.le hr.le)) c0
    have bu := mul_le_mul_of_nonneg_right hb1.le (mul_nonneg hr.le c0)
    nlinarith only [x1,w1,hu,u1,bu,mul_nonneg hb.le hxr,
      mul_nonneg (sub_nonneg.mpr hb1.le) (mul_nonneg hr.le w0)]
  have den : 1/2 ≤ 1-F (r*x) := by linarith [le_abs_self (F (r*x))]
  have hden : 0 < 1-F (r*x) := by linarith
  have xr1 : r*x ≤ 1 := by nlinarith only [mul_le_mul_of_nonneg_left cx hr.le,hsmall,mul_nonneg hr.le c0]
  have u' : |u/(b*r)| ≤ e*U := by
    rw [abs_div,abs_of_pos (mul_pos hb hr),div_le_iff₀ (mul_pos hb hr)]
    linarith only [hu]
  have v' : |v/b| ≤ e*U := by
    rw [abs_div,abs_of_pos hb,div_le_iff₀ hb]; linarith only [hv]
  have u'' : |u/b| ≤ r*U := by
    rw [abs_div,abs_of_pos hb,div_le_iff₀ hb]
    nlinarith only [hu,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he1 (mul_nonneg hb.le hr.le)) c0]
  have jident : J F (T*r) (r*x)/b-(1-x^(k+1)) =
      r*(x^(k+2)-w)-u/b-(1-r*x)*(v/b) := by
    unfold J
    rw [hD,hFr,pow_succ x (k+1)]
    field_simp
    ring
  have hJ : |J F (T*r) (r*x)/b-(1-x^(k+1))| ≤ 2*(r+e)*U := by
    rw [jident]
    apply (abs_sub _ _).trans
    apply (add_le_add
      ((abs_sub _ _).trans (add_le_add (show |r*(x^(k+2)-w)| ≤ r*U by
        rw [abs_of_nonneg (mul_nonneg hr.le (sub_nonneg.mpr wx))]
        exact mul_le_mul_of_nonneg_left (by linarith) hr.le) u'')) (show |(1-r*x)*(v/b)| ≤ e*U by
          rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr xr1)]
          exact (mul_le_mul_of_nonneg_right (show 1-r*x ≤ 1 by linarith) (abs_nonneg _)).trans
            (by simpa using v'))).trans
    nlinarith only [mul_nonneg he c0]
  have hid : barrier F (r*x)/(b*r)-model k x =
      (F (r*x)*(x-w)-u/(b*r))/(1-F (r*x)) := by
    unfold barrier model
    change (r*x-F (r*x))/(1-F (r*x))/(b*r)-(x-w) = _
    field_simp [hden.ne',hb.ne',hr.ne']
    rw [hFr]
    ring
  have hH : |barrier F (r*x)/(b*r)-model k x| ≤ 2*(3*r*U^2+e*U) := by
    rw [hid,abs_div,abs_of_pos hden,div_le_iff₀ hden]
    apply (abs_sub _ _).trans
    rw [abs_mul]
    have a := mul_le_mul aF aw (abs_nonneg _) (by positivity : 0 ≤ 3*U*r)
    nlinarith only [a,u',mul_le_mul_of_nonneg_left den (by positivity : 0 ≤ 2*(3*r*U^2+e*U))]
  change _ ∧ _ ≤ 20*U^2*(r+e) ∧ _ ≤ 20*U^2*(r+e)
  refine ⟨den,hJ.trans ?_,hH.trans ?_⟩
  · nlinarith only [mul_le_mul_of_nonneg_right c2 (add_nonneg hr.le he),
      mul_nonneg (add_nonneg hr.le he) (sq_nonneg U)]
  · nlinarith only [mul_le_mul_of_nonneg_right c2 he,
      mul_nonneg hr.le (sq_nonneg U),mul_nonneg he (sq_nonneg U)]

end GTAll.FixedOrder
