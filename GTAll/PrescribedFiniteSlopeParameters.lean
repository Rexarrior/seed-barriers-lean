import GTAll.PrescribedBrownianUnits
namespace GTAll.Prescribed
open Real

/-- Every prescribed real slope can be realized by positive degree scale
s and nonnegative spread z. The formula uses the actual curvature limit
one and the normalized variance z² of the two classes. -/
theorem finite_slope_filler_parameters (c ℓ : ℝ) (cp : 0<c) :
    ∃ s z : ℝ,0<s ∧ 0≤z ∧ (c+1-z^2)*((1/s^5)/1)^((3:ℝ)⁻¹)=ℓ := by
  let h := 1+|ℓ|
  have hp : 0<h := add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg _)
  let s := ((h^3)⁻¹)^((5:ℝ)⁻¹)
  let z := sqrt (c+1-ℓ/h)
  have bound : ℓ/h≤1 := (div_le_one hp).mpr (by dsimp only [h]; linarith only [le_abs_self ℓ])
  have pos : 0≤c+1-ℓ/h := by linarith only [cp,bound]
  have S : s^5=(h^3)⁻¹ := by
    simpa [s] using rpow_inv_natCast_pow (inv_nonneg.mpr (pow_nonneg hp.le 3)) (by decide : (5:ℕ)≠0)
  have cube : (h ^ (3:ℕ)) ^ ((3:ℝ)⁻¹) = h := by
    simpa using Real.pow_rpow_inv_natCast hp.le (by decide : (3:ℕ)≠0)
  refine ⟨s,z,rpow_pos_of_pos (inv_pos.mpr (pow_pos hp _)) _,sqrt_nonneg _,?_⟩
  rw [show z^2=c+1-ℓ/h from sq_sqrt pos,S,one_div,inv_inv,div_one,
    cube]
  field_simp [hp.ne']
end GTAll.Prescribed
