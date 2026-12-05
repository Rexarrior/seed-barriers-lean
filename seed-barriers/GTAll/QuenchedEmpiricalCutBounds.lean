import GTAll.QuenchedCutCoefficientWidth
import GTAll.ReferenceProjectedInputs
import GTAll.RetainedRectangleInputs
namespace GTAll.Quenched
open Real Set

/-- All coefficient and aperture prices at a shifted cut, expressed using
the four observed counts. The row bound M₂≤n comes from the actual population. -/
theorem empirical_cut_bounds {n d c q qmin B X k j F e ℓ : ℝ} (v : ReferenceCoefficients)
    (np : 0<n) (d2 : 2≤d) (cp : 0<c) (qp : 0<qmin) (qq : qmin≤q) (q1 : q≤1) (Bp : 0<B)
    (Xn : 0≤X) (positive : 0≤v.firstCount) (pop : v.secondCount≤n)
    (band : inCoefficientBand c n d q v) (deg : d^7≤n) :
    let H := B*n/d^4
    let L := (n-v.firstCount)/n
    let a := v.secondCount*(d/n)^2
    let s := 1+d/n*v.susceptibility
    let γ := v.susceptibility/n
    let t := (d/n)^2*v.third
    let lo := 1/(2*c)/2
    let U := 1+2/c
    let g := 2/c
    let w := sqrt (n/(q*d^3))
    let A := 1/lo+g*X/qmin
    let C := X*(1+g*(1/lo+U*B))+g^2*X^2/(2*qmin)+U^2/2
    let D := X*w*(|L-1|+γ*(1/(lo*d)+a*s*H))+a*γ^2*(X*w)^2/2
    F∈Icc 0 H → lo*d≤s-t*H → a*retainedMass s (γ*k) t F*(s-t*F)=1 → |j-k|≤X*w →
    1≤w ∧ 0≤1-v.firstCount*(d/n) ∧ 0≤γ ∧ 0≤t ∧ 0≤s ∧
    qmin*d^2/(2*n)≤a ∧ a≤d^2/n ∧ s≤U*d ∧ |a*retainedMass s (γ*j) t F|≤A/d ∧
    (e+D+w/sqrt ℓ+a*s^2/2)/w≤e/w+C/d+1/sqrt ℓ := by
  intro H L a s γ t lo U g w A C D fc slope stat bud
  have d1 : 1≤d := by linarith
  have dp := zero_lt_one.trans_le d1
  have qpos := qp.trans_le qq
  have lop : 0<lo := by dsimp only [lo]; positivity
  have count : 0≤1-v.firstCount*(d/n) := by
    have b := (abs_le.mp band.1).1
    by_contra! bad
    exact (not_le_of_gt (mul_neg_of_pos_of_neg dp bad)) (by linarith only [b,cp])
  obtain ⟨_,_,gn,gu,tn,_,sl,su,_,_⟩ := retained_rectangle_inputs np d2 cp qpos Bp count band.2.1 band.2.2.1 band.2.2.2
  have sn : 0≤s := le_trans (by positivity : 0≤1/(2*c)*d) sl
  have w1 : 1≤w := by
    apply Real.one_le_sqrt.mpr
    apply (one_le_div (mul_pos qpos (pow_pos dp 3))).mpr
    exact (mul_le_of_le_one_left (pow_nonneg dp.le 3) q1).trans ((pow_le_pow_right₀ d1 (by decide : 3≤7)).trans deg)
  have amax : a≤d^2/n := (mul_le_mul_of_nonneg_right pop (sq_nonneg (d/n))).trans_eq (by field_simp; ring)
  have amin : qmin*d^2/(2*n)≤a := by
    have lowerCount := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left qq np.le) (by norm_num : (0:ℝ)≤2)).trans band.2.1.1
    calc _ = (n*qmin/2)*(d/n)^2 := by field_simp; ring
         _ ≤ _ := mul_le_mul_of_nonneg_right lowerCount (sq_nonneg _)
  have an : 0≤a := (by positivity : 0≤qmin*d^2/(2*n)).trans amin
  have der := slope.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left fc.2 tn) _)
  have coef := shifted_cut_coefficient_bound np dp qp qq lop an amax gn gu Xn der stat w1 bud
  have aperture := cut_sign_strip_width (e:=e) (ℓ:=ℓ) np dp qp qq lop Bp.le Xn an amax sn su gn positive
    (by linarith only [count]) gu ((pow_le_pow_right₀ d1 (by decide : 5≤7)).trans deg) w1
  exact ⟨w1,count,gn,tn,sn,amin,amax,su,coef,aperture⟩
end GTAll.Quenched
