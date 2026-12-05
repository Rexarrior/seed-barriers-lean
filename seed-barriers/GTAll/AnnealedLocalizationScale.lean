import GTAll.AnnealedAdmissibleBudget

namespace GTAll.ERCenter
open Real

/-- A power-sized strip gives explicit vanishing prices in the same
manuscript growth window. This choice is used for the named window
conclusion independently of the separately tracked logarithmic strip. -/
theorem localization_scale_price {n d q q₀ L K ε : ℝ} (d2 : 2≤d) (n7 : d^7≤n)
    (qp : 0<q) (q1 : q≤1) (q₀p : 0<q₀) (Lp : 0≤L) (Kp : 0≤K) (ep : 0<ε) :
    let a := sqrt (sqrt d)
    let R := n/(d^3*a)
    let w := sqrt (n/(q*d^3))
    let E := ε*w/2
    let G := q₀*d^2/(64*n)*R^2
    2≤R ∧ d^2≤w ∧ 16*K*(L*n/d^3)/G^2+128*K*R/E^2 ≤
      (16*64^2*K*L/q₀^2)/d+512*K/(ε^2*a) := by
  intro a R w E G
  have dp : 0<d := by linarith only [d2]
  have d1 : 1≤d := by linarith only [d2]
  have np := (pow_pos dp 7).trans_le n7
  have ap : 0<a := sqrt_pos.mpr (sqrt_pos.mpr dp)
  have a4 : a^4=d := by
    change (sqrt (sqrt d))^4=d
    rw [show 4=2*2 by decide,pow_mul,sq_sqrt (sqrt_nonneg _),sq_sqrt dp.le]
  have sd : sqrt d≤d := (sq_le_sq₀ (sqrt_nonneg _) dp.le).mp
    ((sq_sqrt dp.le).le.trans (by nlinarith only [mul_le_mul_of_nonneg_left d1 dp.le]))
  have sd1 := (Real.one_le_sqrt.mpr d1)
  have asap : a≤sqrt d := (sq_le_sq₀ ap.le (sqrt_nonneg _)).mp
    ((sq_sqrt (sqrt_nonneg d)).le.trans (by nlinarith only [mul_le_mul_of_nonneg_left sd1 (sqrt_nonneg d)]))
  have rd : 2≤R := by
    apply (le_div_iff₀ (mul_pos (pow_pos dp 3) ap)).mpr
    calc
      2*(d^3*a) ≤ d*(d^3*d) := mul_le_mul d2 (mul_le_mul_of_nonneg_left (asap.trans sd) (pow_nonneg dp.le _))
        (mul_nonneg (pow_nonneg dp.le _) ap.le) dp.le
      _ = d^5 := by ring
      _ ≤ n := (pow_le_pow_right₀ d1 (by decide : 5≤7)).trans n7
  have ratio := div_pos np (mul_pos qp (pow_pos dp 3))
  have w2 : w^2=n/(q*d^3) := sq_sqrt ratio.le
  have wp := sqrt_pos.mpr ratio
  have ws : d^2≤w := by
    apply (sq_le_sq₀ (sq_nonneg _) wp.le).mp
    rw [w2]; apply (le_div_iff₀ (mul_pos qp (pow_pos dp 3))).mpr
    exact (by calc
      (d^2)^2*(q*d^3)=q*d^7 := by ring
      _ ≤ d^7 := mul_le_of_le_one_left (pow_nonneg dp.le _) q1
      _ ≤ n := n7)
  let C := 16*64^2*K*L/q₀^2
  have cn : 0≤C := by dsimp [C]; positivity
  have middle : 16*K*(L*n/d^3)/G^2=C*(d^6/n) := by
    calc
      _ = C*(d^5*a^4/n) := by dsimp only [G,R,C]; field_simp; ring
      _ = _ := by rw [a4]; ring
  have ratio6 : d^6/n≤1/d := by
    apply (div_le_div_iff₀ np dp).mpr
    simpa only [one_mul,pow_succ] using n7
  have near : 128*K*R/E^2=512*K*q/(ε^2*a) := by
    dsimp only [R,E]
    rw [div_pow,mul_pow,w2]
    field_simp
    ring
  refine ⟨rd,ws,?_⟩
  rw [middle,near]
  apply add_le_add
  · simpa only [mul_one_div] using mul_le_mul_of_nonneg_left ratio6 cn
  · exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity : 0≤512*K) q1) (by positivity)

end GTAll.ERCenter
