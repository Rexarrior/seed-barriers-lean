import GTAll.TypedJets
import GTAll.ERScale

namespace GTAll.TypedMargin
open Filter Set GTAll.Prescribed GTAll.ERCenter
set_option autoImplicit false

theorem quadratic_error {F : ℝ → ℝ} {K b M : ℝ} (sm : ContDiff ℝ 3 F) (zero : F 0=0)
    (one : deriv F 0=1-b) (two : iteratedDeriv 2 F 0=K) (Mp : 0≤M)
    (third : ∀ z∈Icc 0 1,|iteratedDeriv 3 F z|≤M) {z : ℝ} (hz : z∈Icc 0 1) :
    |F z-z+b*z-K*z^2/2|≤M*z^3/2 := by
  have cur (t) (ht : t∈Icc (0:ℝ) z) : iteratedDeriv 2 F t∈Icc (K-M*z) (K+M*z) := by
    have h := (curvature_lipschitz sm two third t ⟨ht.1,ht.2.trans hz.2⟩).trans
      (mul_le_mul_of_nonneg_left ht.2 Mp)
    constructor <;> linarith only [(abs_le.mp h).1,(abs_le.mp h).2]
  have t := taylor_sandwich sm (left_mem_Icc.mpr hz.1) (right_mem_Icc.mpr hz.1) cur
  rw [zero,one,sub_zero,sub_zero] at t
  apply abs_le.mpr
  constructor <;> nlinarith only [t.1,t.2]

theorem completed_square {b K : ℝ} (kp : 0<K) (z : ℝ) :
    -b*z+K*z^2/2= -(b^2/(2*K))+K*(z-b/K)^2/2 := by field_simp; ring

theorem upper_early {F α b K z e γ : ℝ} (kp : 0<K)
    (γ1 : γ≤1) (fp : 0≤F) (smallF : F≤γ/8)
    (high : (1+γ/2)*(b^2/(2*K))≤α) (error : |F-z+b*z-K*z^2/2|≤e)
    (budget : e≤γ*(b^2/(2*K))/8) :
    γ*(b^2/(2*K))/8≤α+(1-α)*F-z := by
  let A := b^2/(2*K)
  have ap : 0≤A := by dsimp [A]; positivity
  have f1 : F≤1 := by linarith
  have shift := mul_le_mul_of_nonneg_right high (sub_nonneg.mpr f1)
  have leak : (1+γ/2)*A*F≤γ*A/4 := by
    have h := mul_le_mul (by linarith : 1+γ/2≤2) smallF fp (by norm_num)
    nlinarith only [mul_le_mul_of_nonneg_right h ap]
  have base : -A≤ -b*z+K*z^2/2 := by rw [completed_square kp]; dsimp [A]; nlinarith only [mul_nonneg kp.le (sq_nonneg (z-b/K))]
  change e≤γ*A/8 at budget
  change (1+γ/2)*A*(1-F)≤α*(1-F) at shift
  change γ*A/8≤_
  nlinarith only [(abs_le.mp error).1,shift,leak,base,budget]

theorem lower_early {F α b K e γ : ℝ} (kp : 0<K) (fp : 0≤F) (seed : 0≤α)
    (low : α≤(1-γ/2)*(b^2/(2*K))) (error : |F-b/K+b*(b/K)-K*(b/K)^2/2|≤e)
    (budget : e≤γ*(b^2/(2*K))/8) : α+(1-α)*F-b/K≤ -γ*(b^2/(2*K))/4 := by
  have z := completed_square (b:=b) kp (b/K)
  simp only [sub_self,zero_pow (by decide : 2≠0),mul_zero,zero_div,add_zero] at z
  nlinarith only [(abs_le.mp error).2,mul_nonneg seed fp,low,budget,z,(abs_nonneg _).trans (error.trans budget)]

theorem medium_response {F : ℝ → ℝ} {K b R z : ℝ} (sm : ContDiff ℝ 3 F) (zero : F 0=0)
    (one : deriv F 0=1-b) (hz : z∈Icc 0 R)
    (cur : ∀ t∈Icc 0 R,iteratedDeriv 2 F t∈Icc (K/2) (3*K/2)) (start : 8*b≤K*z) :
    K*z^2/8≤F z-z := by
  have slope := taylor_sandwich sm (left_mem_Icc.mpr (hz.1.trans hz.2)) hz cur
  rw [zero,one,sub_zero,sub_zero] at slope
  nlinarith only [slope.1,mul_le_mul_of_nonneg_right start hz.1]

end GTAll.TypedMargin
