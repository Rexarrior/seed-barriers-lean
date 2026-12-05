import GTAll.CubicPeak
import GTAll.CubicBands

namespace GTAll.CubicFold
open Set

/-- A common bound for both profile polynomials on the compact parameter and
    space box, and for the constants in the Taylor remainders. -/
theorem profile_cap {B₀ B₁ K₀ L₀ L₁ T C : ℝ} :
    ∃ W : ℝ, 1 ≤ W ∧ T ≤ W ∧ L₁ ≤ W ∧ C*T^4/6 ≤ W ∧ C*T^3/2 ≤ W ∧ C*T^2 ≤ W ∧
      ∀ p ∈ box B₀ B₁ K₀ L₀ L₁, ∀ x ∈ Icc 0 T, |P p.1 p.2.1 p.2.2 x| ≤ W ∧
      |Q p.1 p.2.1 p.2.2 x| ≤ W := by
  let space := box B₀ B₁ K₀ L₀ L₁ ×ˢ Icc 0 T
  let env (q : Params × ℝ) := max |P q.1.1 q.1.2.1 q.1.2.2 q.2| |Q q.1.1 q.1.2.1 q.1.2.2 q.2|
  have cont : Continuous env := by unfold env P Q; fun_prop
  have comp : IsCompact space := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).prod isCompact_Icc
  obtain ⟨u,hu⟩ := comp.bddAbove_image cont.continuousOn
  let W := max 1 (max T (max L₁ (max (C*T^4/6) (max (C*T^3/2) (max (C*T^2) u)))))
  have hW : 1 ≤ W ∧ T ≤ W ∧ L₁ ≤ W ∧ C*T^4/6 ≤ W ∧ C*T^3/2 ≤ W ∧ C*T^2 ≤ W ∧ u ≤ W := by
    have h : max 1 (max T (max L₁ (max (C*T^4/6) (max (C*T^3/2) (max (C*T^2) u))))) ≤ W := le_rfl
    simpa only [max_le_iff] using h
  refine ⟨W,hW.1,hW.2.1,hW.2.2.1,hW.2.2.2.1,hW.2.2.2.2.1,hW.2.2.2.2.2.1,?_⟩
  intro p hp x hx
  have b := (hu (mem_image_of_mem env (show (p,x) ∈ space from ⟨hp,hx⟩))).trans hW.2.2.2.2.2.2
  exact max_le_iff.mp b

/-- Uniform signed-curvature profiles at the scale t=1/d. -/
theorem profiles {T d B K L C W : ℝ} {F : ℝ → ℝ} (h : Data T d B K L C F)
    (hW : 1 ≤ W) (htW : T ≤ W) (hsmall : 6*W ≤ d)
    (h4 : C*T^4/6 ≤ W) (h3 : C*T^3/2 ≤ W) (h2 : C*T^2 ≤ W)
    {x : ℝ} (hx : x ∈ Icc 0 T) (p : |P B K L x| ≤ W) (q : |Q B K L x| ≤ W) :
    let z := x/d^2
    1/2 ≤ 1-F z ∧ |F z| ≤ 3*W/d^2 ∧
    |d*J T d F z - Q B K L x| ≤ 10*W^2/d ∧
    |d^3*barrier F z - P B K L x| ≤ 10*W^2/d ∧
    |der 2 T d F z/d-(K+L*x)| ≤ W/d := by
  dsimp only
  let t := d⁻¹
  let z := x/d^2
  let N := d^3*(z-F z)
  let V := d*(1-der 1 T d F z)
  have hd := h.dpos
  have ht : 0 < t := inv_pos.mpr hd
  have ht1 : t ≤ 1 := (inv_le_one₀ hd).mpr (by linarith)
  have W0 : 0 ≤ W := by linarith
  have t2 : t^2 ≤ t := by nlinarith only [mul_nonneg ht.le (sub_nonneg.mpr ht1)]
  have Wsq : W ≤ W^2 := by nlinarith only [mul_nonneg W0 (sub_nonneg.mpr hW)]
  have small : 6*W*t ≤ 1 := by
    change 6*W*d⁻¹ ≤ 1
    rw [← div_eq_mul_inv,div_le_one hd]; exact hsmall
  have wz : 0 ≤ z := div_nonneg hx.1 (sq_nonneg _)
  have zrel : z = x*t^2 := by dsimp [z,t]; field_simp
  have zcap : z ≤ W*t^2 := zrel ▸ mul_le_mul_of_nonneg_right (hx.2.trans htW) (sq_nonneg _)
  have z1 : z ≤ 1 := by nlinarith only [zcap,small,mul_le_mul_of_nonneg_left t2 W0,mul_nonneg W0 ht.le]
  obtain ⟨a,b,c,_⟩ := scaled_taylor h hx
  have en : |N-P B K L x| ≤ W*t := by
    apply a.trans
    convert mul_le_mul_of_nonneg_right h4 ht.le using 1; dsimp [t]; ring
  have ev : |V-Q B K L x| ≤ W*t := by
    apply b.trans
    convert mul_le_mul_of_nonneg_right h3 ht.le using 1; dsimp [t]; ring
  have ncap : |N| ≤ 2*W := by
    have hn := abs_add_le (N-P B K L x) (P B K L x)
    rw [sub_add_cancel] at hn
    nlinarith only [hn,en,p,mul_le_mul_of_nonneg_left ht1 W0]
  have fRel : F z = z-N*t^3 := by dsimp [N,t]; field_simp
  have fcap : |F z| ≤ 3*W*t^2 := by
    rw [fRel]
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg wz,abs_mul,abs_of_nonneg (pow_nonneg ht.le 3)]
    nlinarith only [zcap,mul_le_mul_of_nonneg_right ncap (pow_nonneg ht.le 3),
      mul_le_mul_of_nonneg_left ht1 (mul_nonneg W0 (sq_nonneg t))]
  have den : 1/2 ≤ 1-F z := by
    nlinarith only [le_abs_self (F z),fcap,small,mul_le_mul_of_nonneg_left t2 W0]
  have Jrel : d*J T d F z-Q B K L x =
      (1-z)*(V-Q B K L x)-z*Q B K L x+N*t^2 := by
    dsimp [J,V,N,t]; field_simp; ring
  have jcap : |d*J T d F z-Q B K L x| ≤ 10*W^2*t := by
    rw [Jrel]
    apply (abs_add_le _ _).trans
    apply (add_le_add_right (abs_sub _ _) _).trans
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr z1),abs_of_nonneg wz,
      abs_of_nonneg (sq_nonneg t)]
    have a1 := mul_le_mul_of_nonneg_right (show 1-z ≤ 1 by linarith) (abs_nonneg (V-Q B K L x))
    have a2 := mul_le_mul zcap q (abs_nonneg _) (mul_nonneg W0 (sq_nonneg t))
    nlinarith only [a1,ev,a2,mul_le_mul_of_nonneg_right ncap (sq_nonneg t),
      mul_le_mul_of_nonneg_left t2 (sq_nonneg W),mul_le_mul_of_nonneg_left t2 W0,
      mul_le_mul_of_nonneg_right Wsq ht.le,mul_nonneg (sq_nonneg W) ht.le]
  have Hrel : d^3*barrier F z-P B K L x = ((N-P B K L x)+P B K L x*F z)/(1-F z) := by
    dsimp [barrier,N]; field_simp [show 1-F z ≠ 0 by linarith]; ring
  have hcap : |d^3*barrier F z-P B K L x| ≤ 10*W^2*t := by
    have hden : 0 < 1-F z := by linarith
    rw [Hrel,abs_div,abs_of_pos hden,div_le_iff₀ hden]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    have a2 := mul_le_mul p fcap (abs_nonneg _) W0
    nlinarith only [en,a2,mul_le_mul_of_nonneg_left t2 (sq_nonneg W),
      mul_le_mul_of_nonneg_right Wsq ht.le,mul_le_mul_of_nonneg_left den (by positivity : 0 ≤ 10*W^2*t),
      mul_nonneg (sq_nonneg W) ht.le]
  exact ⟨den,by simpa [t,div_eq_mul_inv] using fcap,by simpa [t,div_eq_mul_inv] using jcap,
    by simpa [t,div_eq_mul_inv] using hcap,c.trans (div_le_div_of_nonneg_right h2 hd.le)⟩

end GTAll.CubicFold
