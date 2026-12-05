import GTAll.QueueNormalizedCosts

namespace GTAll.Quenched
open Real

/-- Normalize the integrated physical error after the true fourth component
power has been averaged on the environment band. All coefficients are fixed
before n, d and q₂. -/
theorem normalize_integrated_queue_costs {A B D C : ℝ} (an : 0≤A) (bn : 0≤B) (dn : 0≤D) (cn : 0≤C) :
    ∃ K>0,∀ {n d q : ℝ},0<n → 1≤d → 0<q → q≤1 →
      let w := sqrt (n/(q*d^3))
      17*B^2*(d^5/n)+(B*sqrt n/d^2+
        (4*A*sqrt n/d^2+(4*A^3/3+B*A^2/2)*(n/d^6)+A/2+8*B^2*d)+
        (D/d)*(C*(sqrt n/d+n/d^5+1)))/w≤
        K*(sqrt (d⁻¹)+sqrt (n/d^9)+sqrt (d^5/n)+w⁻¹+d^5/n) := by
  let a := B+4*A+D*C
  let b := 4*A^3/3+B*A^2/2+D*C
  let c := 8*B^2
  let e := A/2+D*C
  let k := 17*B^2
  have ap : 0≤a := by dsimp [a]; positivity
  have bp : 0≤b := by dsimp [b]; positivity
  have cp : 0≤c := by dsimp [c]; positivity
  have ep : 0≤e := by dsimp [e]; positivity
  have kp : 0≤k := by dsimp [k]; positivity
  let K := 1+a+b+c+e+k
  have all : a≤K ∧ b≤K ∧ c≤K ∧ e≤K ∧ k≤K := by
    dsimp only [K]
    refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith only [ap,bp,cp,ep,kp]
  refine ⟨K,by dsimp only [K]; linarith,?_⟩
  intro n d q np d1 qp q1
  have dp := zero_lt_one.trans_le d1
  let w := sqrt (n/(q*d^3))
  have wp : 0<w := sqrt_pos.mpr (by positivity)
  obtain ⟨first,second,third⟩ := normalized_queue_costs np qp q1 dp
  have free : D*C/d≤D*C := by
    simpa only [div_one] using div_le_div_of_nonneg_left (mul_nonneg dn cn) zero_lt_one d1
  have budget : B*sqrt n/d^2+(4*A*sqrt n/d^2+(4*A^3/3+B*A^2/2)*(n/d^6)+A/2+8*B^2*d)+
      (D/d)*(C*(sqrt n/d+n/d^5+1))≤a*(sqrt n/d^2)+b*(n/d^6)+c*d+e := by
    dsimp only [a,b,c,e]
    calc _ = (B+4*A+D*C)*(sqrt n/d^2)+(4*A^3/3+B*A^2/2+D*C)*(n/d^6)+
              8*B^2*d+(A/2+D*C/d) := by field_simp; ring
         _ ≤ _ := add_le_add_left (add_le_add_left free _) _
  have x := mul_le_mul (all.1) first (by positivity) (by dsimp only [K]; positivity)
  have y := mul_le_mul (all.2.1) second (by positivity) (by dsimp only [K]; positivity)
  have z := mul_le_mul (all.2.2.1) third (by positivity) (by dsimp only [K]; positivity)
  have ee := mul_le_mul_of_nonneg_right all.2.2.2.1 (inv_nonneg.mpr wp.le)
  have ff := mul_le_mul_of_nonneg_right all.2.2.2.2 (by positivity : 0≤d^5/n)
  apply (add_le_add_left (div_le_div_of_nonneg_right budget wp.le) _).trans
  change k*(d^5/n)+(a*(sqrt n/d^2)+b*(n/d^6)+c*d+e)/w≤_
  change a*((sqrt n/d^2)/w)≤_ at x
  change b*((n/d^6)/w)≤_ at y
  change c*(d/w)≤_ at z
  change _ ≤ K*(sqrt (d⁻¹)+sqrt (n/d^9)+sqrt (d^5/n)+w⁻¹+d^5/n)
  convert (add_le_add ff (add_le_add (add_le_add (add_le_add x y) z) ee)) using 1 <;> ring

end GTAll.Quenched
