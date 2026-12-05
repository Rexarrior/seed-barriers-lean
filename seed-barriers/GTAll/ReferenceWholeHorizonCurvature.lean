import GTAll.DeadlineStationaryCurve

namespace GTAll.Quenched
open Set

/-- Both sides of the stationary rank on the entire retained horizon,
including the endpoints and arbitrary real ranks. The lower derivative
is computed at H, which controls the secant slope of the quadratic mass
even when h is to the right of F. -/
theorem whole_horizon_retained_curvature {k M s b t F H m : ℝ}
    (Mn : 0≤M) (tn : 0≤t) (mn : 0≤m) (slope : m≤s-t*H)
    (mass : 0≤retainedMass s b t F) (curve : t*retainedMass s b t F≤m^2/2)
    (center : F∈Icc 0 H) (zero : retainedQueue k M s b t F=0)
    (stationary : M*retainedMass s b t F*(s-t*F)=1) :
    ∀ h∈Icc 0 H,M*m^2/4*(h-F)^2≤retainedQueue k M s b t h ∧
      retainedQueue k M s b t h≤M*s^2/2*(h-F)^2 := by
  intro h hh
  let a := s-t*F+t*(F-h)/2
  have lo : m≤a := by
    dsimp only [a]
    nlinarith only [slope,mul_le_mul_of_nonneg_left center.2 tn,mul_le_mul_of_nonneg_left hh.2 tn]
  have hi : a≤s := by
    dsimp only [a]
    nlinarith only [mul_nonneg tn center.1,mul_nonneg tn hh.1]
  have ar := pow_le_pow_left₀ mn lo 2
  have al := pow_le_pow_left₀ (mn.trans lo) hi 2
  have low : m^2/2≤a^2-retainedMass s b t F*t := by
    rw [mul_comm (retainedMass s b t F) t]
    exact (by ring : m^2/2=m^2-m^2/2).le.trans (sub_le_sub ar curve)
  have high : a^2-retainedMass s b t F*t≤s^2 := (sub_le_self _ (mul_nonneg mass tn)).trans al
  have id := stationary_queue_identity zero stationary (F-h)
  rw [show F-(F-h)=h by ring] at id
  change retainedQueue k M s b t h=M/2*(F-h)^2*(a^2-retainedMass s b t F*t) at id
  have scale : 0≤M/2*(F-h)^2 := mul_nonneg (div_nonneg Mn (by norm_num)) (sq_nonneg _)
  rw [id]
  constructor
  · exact (by ring : M*m^2/4*(h-F)^2=M/2*(F-h)^2*(m^2/2)).le.trans
      (mul_le_mul_of_nonneg_left low scale)
  · exact (mul_le_mul_of_nonneg_left high scale).trans_eq (by ring)

/-- The actual retained queue at a different integer or real budget has
the displayed affine term and an exact quadratic remainder at every rank.
This keeps the center budget and the tested budget distinct. -/
theorem retained_budget_difference (L M s γ t k a h : ℝ) :
    retainedQueue (L*a) M s (γ*a) t h-retainedQueue (L*k) M s (γ*k) t h =
      (a-k)*(L+γ*M*retainedMass s (γ*k) t h)+M*γ^2*(a-k)^2/2 := by
  dsimp only [retainedQueue,retainedMass]
  ring
end GTAll.Quenched
