import GTAll.DeadlineScalePayment

namespace GTAll.Quenched

/-- Stationarity and the two source mask bands compare ρ* to the actual
deterministic cap cn/(q₂d³). The curvature-slope remainder is the original
p²S₃h term. Constants here suffice for the paper's 1/(8 log² n) margin. -/
theorem stationary_cap_from_refined_bands {n c q d ℓ M S B ρ : ℝ}
    (nc : 0<n) (cc : 0<c) (qc : 0<q) (dc : 0<d) (large : 1≤ℓ)
    (stationary : M*(d/n)^2*ρ*(1+(d/n)*S-B)=1)
    (two : |M/(n*q)-1|≤1/(64*ℓ^2)) (sus : |c*S/n-1|≤1/(64*ℓ^2))
    (rem : |(c/d)*(1-B)|≤1/(64*ℓ^2)) :
    let t := c*n/(q*d^3)
    |ρ-t|≤(t/ℓ^2)/8 := by
  let t := c*n/(q*d^3)
  let a := M/(n*q)
  let b := c*S/n+c/d*(1-B)
  let ε := 1/(64*ℓ^2)
  have tp : 0<t := by dsimp [t]; positivity
  have lp : 0<ℓ := by linarith
  have ep : 0≤ε := by dsimp [ε]; positivity
  have small : ε≤1/64 := by
    dsimp [ε]; apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    nlinarith [sq_nonneg (ℓ-1)]
  have hA : |a-1|≤ε := two
  have hB : |b-1|≤2*ε := by
    rw [show b-1=(c*S/n-1)+c/d*(1-B) by dsimp [b]; ring]
    exact (abs_add_le _ _).trans (by change _≤2*(1/(64*ℓ^2)); linarith only [sus,rem])
  have aa : |a|≤1+ε := by rw [show a=(a-1)+1 by ring]; exact (abs_add_le _ _).trans (by simpa [add_comm] using add_le_add_right hA 1)
  have hAB : |a*b-1|≤4*ε := by
    rw [show a*b-1=a*(b-1)+(a-1) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    have prod := mul_le_mul aa hB (abs_nonneg _) (by linarith : 0≤1+ε)
    nlinarith [mul_nonneg ep (show 0≤1/2-ε by linarith)]
  have floor : 1/2≤a*b := by
    calc (1/2:ℝ)≤1-4*ε := by linarith only [small]
         _ ≤ a*b := by linarith only [(abs_le.mp hAB).1]
  have scale : ρ*(a*b)=t := by
    have coeff : a*b=t*(M*(d/n)^2*(1+(d/n)*S-B)) := by
      dsimp [a,b,t]; field_simp; ring
    rw [coeff,show ρ*(t*(M*(d/n)^2*(1+(d/n)*S-B)))=t*(M*(d/n)^2*ρ*(1+(d/n)*S-B)) by ring,stationary,mul_one]
  have rp : 0<ρ := by
    apply pos_of_mul_pos_left (scale.symm ▸ tp)
    exact (by norm_num : (0:ℝ)≤1/2).trans floor
  have upper : ρ≤2*t := by
    calc ρ = 2*(ρ*(1/2)) := by ring
         _ ≤ 2*(ρ*(a*b)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left floor rp.le) (by norm_num)
         _ = _ := by rw [scale]
  have diff : ρ-t=ρ*(1-a*b) := by linarith only [scale,show ρ*(1-a*b)=ρ-ρ*(a*b) by ring]
  change |ρ-t|≤(t/ℓ^2)/8
  rw [diff,abs_mul,abs_of_pos rp,abs_sub_comm]
  exact (mul_le_mul upper hAB (abs_nonneg _) (by positivity)).trans_eq (by dsimp [ε]; ring)

end GTAll.Quenched
