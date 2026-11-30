import GTAll.ReferenceUniformDisplacement

namespace GTAll.Quenched
open Real

/-- Normalize the full-horizon deterministic price at the printed noise
width. The quadratic budget term costs at most a constant divided by d
also when the lower bound for q is the only available information. -/
theorem reference_displacement_width {n d q qmin M s γ M₁ X g B U lo : ℝ}
    (np : 0<n) (dp : 0<d) (qp : 0<qmin) (qlo : qmin≤q)
    (lp : 0<lo) (Bp : 0≤B) (Xn : 0≤X)
    (Mn : 0≤M) (mass : M≤d^2/n) (sn : 0≤s) (sl : s≤U*d)
    (gn : 0≤γ) (atom : 0≤M₁) (count : M₁*(d/n)≤1) (size : γ≤g)
    (wide : 1≤sqrt (n/(q*d^3))) :
    let w := sqrt (n/(q*d^3))
    let H := B*n/d^4
    let L := (n-M₁)/n
    (X*w*(|L-1|+γ*(1/(lo*d)+M*s*H))+M*γ^2*(X*w)^2/2)/w ≤
      (X*(1+g*(1/lo+U*B))+g^2*X^2/(2*qmin))/d := by
  intro w H L
  have qpos := qp.trans_le qlo
  have wp := zero_lt_one.trans_le wide
  have ws : w^2=n/(q*d^3) := sq_sqrt (by positivity)
  have Hn : 0≤H := by dsimp only [H]; positivity
  have pop : |L-1|≤1/d := by
    rw [show L-1= -(M₁/n) by dsimp only [L]; field_simp,abs_neg,abs_of_nonneg (div_nonneg atom np.le)]
    exact (le_div_iff₀ dp).mpr (by rw [show M₁/n*d=M₁*(d/n) by ring]; exact count)
  have prod := mul_le_mul_of_nonneg_right (mul_le_mul mass sl sn (by positivity)) Hn
  have norm : (d^2/n)*(U*d)*H=U*B/d := by dsimp only [H]; field_simp; ring
  rw [norm] at prod
  have coeff := add_le_add pop (mul_le_mul size (add_le_add_left prod (1/(lo*d))) (by positivity) (gn.trans size))
  have quadratic : M*γ^2*(X*w)^2≤g^2*X^2/(qmin*d) := by
    have base := mul_le_mul mass (pow_le_pow_left₀ gn size 2) (sq_nonneg _) (by positivity)
    calc _ ≤ (d^2/n*g^2)*(X*w)^2 := mul_le_mul_of_nonneg_right base (sq_nonneg _)
         _ = g^2*X^2/(q*d) := by rw [mul_pow,ws]; field_simp; ring
         _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (mul_pos qp dp) (mul_le_mul_of_nonneg_right qlo dp.le)
  have posMax : 0≤g^2*X^2/(qmin*d) := by positivity
  have quadW := quadratic.trans (le_mul_of_one_le_right posMax wide)
  apply (div_le_iff₀ wp).mpr
  have res := add_le_add (mul_le_mul_of_nonneg_left coeff (mul_nonneg Xn wp.le))
    (div_le_div_of_nonneg_right quadW (by norm_num : (0:ℝ)≤2))
  exact res.trans_eq (by ring)
end GTAll.Quenched
