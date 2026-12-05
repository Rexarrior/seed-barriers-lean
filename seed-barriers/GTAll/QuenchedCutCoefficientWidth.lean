import GTAll.ReferenceDisplacementWidth
namespace GTAll.Quenched
open Real

/-- On the printed component rectangle the shifted coefficient entering
both rank variance estimates is uniformly of order 1/d. -/
theorem shifted_cut_coefficient_bound {n d q qmin a s γ t k j F lo g X : ℝ}
    (np : 0<n) (dp : 0<d) (qp : 0<qmin) (qq : qmin≤q) (lp : 0<lo)
    (an : 0≤a) (au : a≤d^2/n) (gn : 0≤γ) (gu : γ≤g) (Xn : 0≤X)
    (slope : lo*d≤s-t*F) (stat : a*retainedMass s (γ*k) t F*(s-t*F)=1) :
    let w := sqrt (n/(q*d^3))
    1≤w → |j-k|≤X*w → |a*retainedMass s (γ*j) t F|≤(1/lo+g*X/qmin)/d := by
  intro w wide budget
  have wp : 0<w := zero_lt_one.trans_le wide
  have qpos := qp.trans_le qq
  have ws : w^2=n/(q*d^3) := sq_sqrt (by positivity)
  have slp := (mul_pos lp dp).trans_le slope
  have st : a*retainedMass s (γ*k) t F=1/(s-t*F) := (eq_div_iff slp.ne').mpr stat
  have aw : a*w≤1/(qmin*d) := by
    calc a*w ≤ a*w^2 := mul_le_mul_of_nonneg_left (by nlinarith only [mul_nonneg wp.le (sub_nonneg.mpr wide)]) an
         _ ≤ (d^2/n)*w^2 := mul_le_mul_of_nonneg_right au (sq_nonneg w)
         _ = 1/(q*d) := by rw [ws]; field_simp; ring
         _ ≤ 1/(qmin*d) := one_div_le_one_div_of_le (mul_pos qp dp) (mul_le_mul_of_nonneg_right qq dp.le)
  have id : a*retainedMass s (γ*j) t F=a*retainedMass s (γ*k) t F+(a*γ)*(j-k) := by
    unfold retainedMass
    ring
  rw [id]
  apply (abs_add_le ..).trans
  rw [st,abs_of_pos (one_div_pos.mpr slp),abs_mul,abs_of_nonneg (mul_nonneg an gn)]
  have changeBudget := mul_le_mul_of_nonneg_left budget (mul_nonneg an gn)
  have changeCoef := mul_le_mul aw (mul_le_mul_of_nonneg_right gu Xn) (mul_nonneg gn Xn) (one_div_nonneg.mpr (mul_pos qp dp).le)
  calc _ ≤ 1/(lo*d)+(a*γ)*(X*w) := add_le_add (one_div_le_one_div_of_le (mul_pos lp dp) slope) changeBudget
       _ = 1/(lo*d)+(a*w)*(γ*X) := by ring
       _ ≤ 1/(lo*d)+(1/(qmin*d))*(g*X) := add_le_add_left changeCoef _
       _ = _ := by ring

/-- The normalized displacement, integer-rank rounding and local width
are all controlled uniformly. The residual tolerance e is displayed separately. -/
theorem cut_sign_strip_width {n d q qmin a s γ M₁ X g B U lo e ℓ : ℝ}
    (np : 0<n) (dp : 0<d) (qp : 0<qmin) (qq : qmin≤q) (lp : 0<lo)
    (Bp : 0≤B) (Xn : 0≤X) (an : 0≤a) (mass : a≤d^2/n) (sn : 0≤s) (sl : s≤U*d)
    (gn : 0≤γ) (atom : 0≤M₁) (count : M₁*(d/n)≤1) (size : γ≤g)
    (degree : d^5≤n) (wide : 1≤sqrt (n/(q*d^3))) :
    let w := sqrt (n/(q*d^3))
    let H := B*n/d^4
    let D := X*w*(|(n-M₁)/n-1|+γ*(1/(lo*d)+a*s*H))+a*γ^2*(X*w)^2/2
    (e+D+w/sqrt ℓ+a*s^2/2)/w ≤ e/w+
      ((X*(1+g*(1/lo+U*B))+g^2*X^2/(2*qmin))+U^2/2)/d+1/sqrt ℓ := by
  intro w H D
  have wp : 0<w := zero_lt_one.trans_le wide
  have dw := reference_displacement_width np dp qp qq lp Bp Xn an mass sn sl gn atom count size wide
  have round' := mul_le_mul mass (pow_le_pow_left₀ sn sl 2) (sq_nonneg _) (by positivity)
  have bound : (d^2/n)*(U*d)^2≤U^2/d := by
    apply (le_div_iff₀ dp).mpr
    rw [show (d^2/n)*(U*d)^2*d=U^2*d^5/n by ring]
    exact (div_le_iff₀ np).mpr (mul_le_mul_of_nonneg_left degree (sq_nonneg U))
  have widen := le_mul_of_one_le_right (div_nonneg (sq_nonneg U) dp.le) wide
  have rd : (a*s^2/2)/w≤U^2/(2*d) := (div_le_iff₀ wp).mpr (by
    calc _ ≤ (U^2/d*w)/2 := div_le_div_of_nonneg_right (round'.trans (bound.trans widen)) (by norm_num)
         _ = _ := by ring)
  change D/w≤_ at dw
  calc _ = e/w+D/w+1/sqrt ℓ+(a*s^2/2)/w := by rw [add_div,add_div,add_div,show w/sqrt ℓ/w=1/sqrt ℓ by rw [div_right_comm,div_self wp.ne']]
       _ ≤ _ := (add_le_add (add_le_add_right (add_le_add_left dw _) _) rd).trans_eq (by ring)
end GTAll.Quenched
