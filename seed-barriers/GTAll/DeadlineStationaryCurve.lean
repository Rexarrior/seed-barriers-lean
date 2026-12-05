import GTAll.DeadlineScalePayment

namespace GTAll.Quenched

/-- The retained quadratic mass and quartic queue of §6 at fixed
environment and fixed seed budget, with constant terms retained. -/
noncomputable def retainedMass (s b t h : ℝ) := s*h+b-t*h^2/2
noncomputable def retainedQueue (k M s b t h : ℝ) := k+M*(retainedMass s b t h)^2/2-h

/-- Exact second-order factorization at the stationary double zero.
Here M includes p squared and t is the coefficient p squared S3.
The rank displacement and all coefficients are real. -/
theorem stationary_queue_identity {k M s b t F : ℝ}
    (zero : retainedQueue k M s b t F=0)
    (stationary : M*retainedMass s b t F*(s-t*F)=1) (x : ℝ) :
    retainedQueue k M s b t (F-x)=
      M/2*x^2*((s-t*F+t*x/2)^2-retainedMass s b t F*t) := by
  have lin := congrArg (fun z : ℝ => x*z) stationary
  dsimp only [retainedMass,retainedQueue] at zero stationary lin ⊢
  linear_combination zero - lin

/-- Uniform quadratic upper and lower nominal-queue envelopes,
including their exact constants throughout the full left interval. -/
theorem stationary_queue_envelope {k M s b t F : ℝ} (M₀ : 0≤M) (t₀ : 0≤t)
    (slope : 0≤s-t*F) (mass : 0≤retainedMass s b t F)
    (zero : retainedQueue k M s b t F=0) (stationary : M*retainedMass s b t F*(s-t*F)=1)
    {h : ℝ} (early : 0≤h) (before : h≤F) :
    let x := F-h
    M/2*x^2*((s-t*F)^2-retainedMass s b t F*t)≤retainedQueue k M s b t h ∧
    retainedQueue k M s b t h≤M/2*x^2*(s-t*F+t*F/2)^2 := by
  let x := F-h
  have xp : 0≤x := sub_nonneg.mpr before
  have small : x≤F := sub_le_self _ early
  have lo : s-t*F≤s-t*F+t*x/2 := le_add_of_nonneg_right (by positivity)
  have hi : s-t*F+t*x/2≤s-t*F+t*F/2 := by gcongr
  have id := stationary_queue_identity zero stationary x
  rw [show F-x=h by dsimp [x]; ring] at id
  dsimp only
  rw [id]
  constructor
  · exact mul_le_mul_of_nonneg_left (sub_le_sub_right (pow_le_pow_left₀ slope lo 2) _) (by positivity)
  · exact mul_le_mul_of_nonneg_left ((sub_le_self _ (mul_nonneg mass t₀)).trans
      (pow_le_pow_left₀ (slope.trans lo) hi 2)) (by positivity)

/-- Upper-rank mass loses at least the stationary derivative times
the rank displacement. The ceil in the upper rank costs at most one
unit of displacement. -/
theorem upper_checkpoint_mass {s b t F J Δ : ℝ} (t₀ : 0≤t) (slope : 0≤s-t*F)
    (positive : 0≤F-(J-1)*Δ) :
    let u := ⌈F-(J-1)*Δ⌉₊
    retainedMass s b t u ≤ retainedMass s b t F-(s-t*F)*((J-1)*Δ-1) := by
  let u := ⌈F-(J-1)*Δ⌉₊
  have ub : (u:ℝ)<F-(J-1)*Δ+1 := Nat.ceil_lt_add_one positive
  have gap : (J-1)*Δ-1≤F-(u:ℝ) := by linarith
  have exactMass : retainedMass s b t (u:ℝ)=retainedMass s b t F-
      (s-t*F)*(F-(u:ℝ))-t*(F-(u:ℝ))^2/2 := by unfold retainedMass; ring
  exact exactMass.trans_le ((sub_le_self _ (by positivity)).trans
    (sub_le_sub_left (mul_le_mul_of_nonneg_left gap slope) _))

end GTAll.Quenched
