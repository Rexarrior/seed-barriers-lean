import GTAll.ReferenceProjectedModulus

namespace GTAll.Service
open Real

/-- Price the physical second moment on the logarithmic strip in the
printed width units. The lengths may be rounded or clipped, provided
that v≤V H/ℓ², so the endpoint allowance can be included in V. -/
theorem reference_strip_moment_price {n d q B ℓ C D V T A G v f S₃ : ℝ}
    (np : 0<n) (dp : 0<d) (qp : 0<q) (q1 : q≤1) (bp : 0≤B) (large : 1≤ℓ)
    (vn : 0≤V) (tn : 0≤T) (an : 0≤A) (gn : 0≤G)
    (length : 0≤v) (horizon : 0≤f) (mass : 0≤S₃) (cube : S₃≤T*n*d^2)
    (coef : A≤C/d) (variation : G≤D/(d*ℓ^2))
    (strip : v≤V*(B*n/d^4)/ℓ^2) (cut : f≤B*n/d^4) :
    let w := sqrt (n/(q*d^3))
    ((128*A^2*v+32*G^2*f)*(d/n)*S₃)/w^2 ≤ (128*C^2*V+32*D^2)*B*T/ℓ^2 := by
  intro w
  have lp := zero_lt_one.trans_le large
  have ws : w^2=n/(q*d^3) := sq_sqrt (by positivity)
  have aa := mul_le_mul (pow_le_pow_left₀ an coef 2) strip length (by positivity)
  have bb := mul_le_mul (pow_le_pow_left₀ gn variation 2) cut horizon (by positivity)
  let t := 128*(C/d)^2*(V*(B*n/d^4)/ℓ^2)+32*(D/(d*ℓ^2))^2*(B*n/d^4)
  have up : 128*A^2*v+32*G^2*f≤t := by dsimp only [t]; linarith only [aa,bb]
  have p := div_pos dp np
  have tn' : 0≤t := by dsimp only [t]; positivity
  have paid := mul_le_mul (mul_le_mul_of_nonneg_right up p.le) cube mass (mul_nonneg tn' p.le)
  rw [ws]
  apply (div_le_div_of_nonneg_right paid (by positivity)).trans
  have id : t*(d/n)*(T*n*d^2)/(n/(q*d^3))=
      q*(128*C^2*V*B*T/ℓ^2+32*D^2*B*T/ℓ^4) := by dsimp only [t]; field_simp; ring
  rw [id]
  apply (mul_le_of_le_one_left (by positivity) q1).trans
  have powers : ℓ^2≤ℓ^4 := by
    have b := one_le_pow₀ large (n:=2)
    nlinarith only [mul_le_mul_of_nonneg_right b (sq_nonneg ℓ)]
  have result := div_le_div_of_nonneg_left (by positivity : 0≤32*D^2*B*T) (sq_pos_of_pos lp) powers
  exact (add_le_add_left result _).trans_eq (by ring)
end GTAll.Service
