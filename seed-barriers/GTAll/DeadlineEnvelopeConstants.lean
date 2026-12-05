import GTAll.DeadlineStationaryLocation

namespace GTAll.Quenched

/-- Uniform quadratic envelopes with constants independent of the environment.
M is the true M₂ p², t the true S₃ p² and H the original H₀. -/
theorem deadline_uniform_curve {k M s b t F H d lo hi mlo mhi : ℝ}
    (dp : 0<d) (Hp : 0<H) (lp : 0<lo) (_hp : 0≤hi) (mp : 0<mlo)
    (tp : 0≤t) (Fp : 0≤F) (mass : 0≤retainedMass s b t F)
    (lowerM : mlo/(H*d^2)≤M) (upperM : M≤mhi/(H*d^2))
    (slope : lo*d≤s-t*F) (upperS : s≤hi*d)
    (small : t*retainedMass s b t F≤(lo*d)^2/2)
    (zero : retainedQueue k M s b t F=0) (stationary : M*retainedMass s b t F*(s-t*F)=1)
    {h : ℝ} (h₀ : 0≤h) (hf : h≤F) :
    (mlo*lo^2/4)*(F-h)^2/H≤retainedQueue k M s b t h ∧
      retainedQueue k M s b t h≤(mhi*hi^2/2)*(F-h)^2/H := by
  have dn : 0<H*d^2 := mul_pos Hp (pow_pos dp _)
  have M₀ := (div_pos mp dn).le.trans lowerM
  have sl := (mul_pos lp dp).le.trans slope
  have curve := stationary_queue_envelope M₀ tp sl mass zero stationary h₀ hf
  have left : (lo*d)^2/2≤(s-t*F)^2-retainedMass s b t F*t := by
    have square := pow_le_pow_left₀ (mul_nonneg lp.le dp.le) slope 2
    linarith only [small,square]
  have upper : 0≤s-t*F+t*F/2 := by linarith [mul_nonneg tp Fp]
  have right : (s-t*F+t*F/2)^2≤(hi*d)^2 := pow_le_pow_left₀ upper (by linarith [mul_nonneg tp Fp]) 2
  have δ := sq_nonneg (F-h)
  constructor
  · apply le_trans _ curve.1
    calc
      _ = ((mlo/(H*d^2))/2*(F-h)^2)*((lo*d)^2/2) := by field_simp; ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right lowerM (by norm_num)) δ) left
        (by positivity) (by positivity)
  · apply curve.2.trans
    calc
      _ ≤ ((mhi/(H*d^2))/2*(F-h)^2)*(hi*d)^2 := mul_le_mul
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right upperM (by norm_num)) δ) right (by positivity)
        (mul_nonneg (div_nonneg (M₀.trans upperM) (by norm_num)) δ)
      _ = _ := by field_simp; ring

end GTAll.Quenched
