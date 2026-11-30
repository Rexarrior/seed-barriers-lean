import GTAll.QueueActualProfileCap
import GTAll.DeadlineStationaryCurve

namespace GTAll.Quenched

/-- A deterministic envelope for the retained mass on the entire early interval.
The component powers, early rank, and seed budget use their original scales. -/
theorem early_mass_envelope {n d B k S₂ S₃ h : ℝ} (np : 0<n) (d1 : 1≤d)
    (b : 0≤B) (kn : 0≤k) (hn : 0≤h) (s2 : 0≤S₂) (s3 : 0≤S₃)
    (two : S₂≤B*n) (three : S₃≤B*n*d^2) (step : h≤B*n/d^4) (budget : k≤B*n/d^4) :
    |retainedMass (1+(d/n)*S₂) (S₂/n*k) ((d/n)^2*S₃) h|≤
      (B+2*B^2+B^3)*(n/d^3) := by
  have dp := zero_lt_one.trans_le d1
  have p := div_nonneg dp.le np.le
  have cmp (j : ℕ) (hj : 3≤j) : n/d^j≤n/d^3 :=
    div_le_div_of_nonneg_left np.le (pow_pos dp _) (pow_le_pow_right₀ d1 hj)
  have hlim : h≤B*(n/d^3) :=
    step.trans ((by ring : B*n/d^4=B*(n/d^4)).le.trans (mul_le_mul_of_nonneg_left (cmp 4 (by decide)) b))
  have contact : d/n*h≤B/d^3 := (mul_le_mul_of_nonneg_left step p).trans_eq (by field_simp; ring)
  have first := mul_le_mul contact two s2 (div_nonneg b (pow_pos dp _).le)
  have y : (d/n)*S₂*h≤B^2*(n/d^3) := by
    calc (d/n)*S₂*h = (d/n*h)*S₂ := by ring
         _ ≤ _ := first
         _ = _ := by ring
  have rat : S₂/n≤B := (div_le_iff₀ np).mpr two
  have second := mul_le_mul rat budget kn b
  have z : S₂/n*k≤B^2*(n/d^3) := second.trans
    ((by ring : B*(B*n/d^4)=B^2*(n/d^4)).le.trans (mul_le_mul_of_nonneg_left (cmp 4 (by decide)) (sq_nonneg B)))
  have last := mul_le_mul (pow_le_pow_left₀ (mul_nonneg p hn) contact 2) three s3 (sq_nonneg _)
  have lim : (d/n)^2*S₃*h^2/2≤B^3*(n/d^3) := by
    calc (d/n)^2*S₃*h^2/2 ≤ (d/n*h)^2*S₃ := by nlinarith only [mul_nonneg (sq_nonneg (d/n*h)) s3]
         _ ≤ _ := last
         _ = B^3*(n/d^4) := by field_simp; ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (cmp 4 (by decide)) (pow_nonneg b 3)
  unfold retainedMass
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (by positivity : 0≤(1+d/n*S₂)*h+S₂/n*k),
    abs_of_nonneg (by positivity : 0≤(d/n)^2*S₃*h^2/2)]
  nlinarith only [hlim,y,z,lim]

end GTAll.Quenched
