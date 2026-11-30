import GTAll.QueueNormalizedCosts
import GTAll.DeadlineStationaryCurve

namespace GTAll.Quenched

/-- All estimates on the unconditioned queue moments at the deterministic row
cutoff. The seed term uses the ordinary population, not all vertices. -/
theorem flat_queue_moment_scales {n d A B D R E f k M₁ S₃ : ℝ}
    (np : 0<n) (dp : 0<d) (_an : 0≤A) (bn : 0≤B)
    (Rn : 0≤R) (_fn : 0≤f) (_kn : 0≤k) (o₁ : 0≤M₁) (s₃ : 0≤S₃)
    (rank : R≤A*n/d^3) (cap : E≤D*n/d^3) (rows : f≤B*n/d^4)
    (budget : k≤B*n/d^4) (ordinary : M₁≤B*n/d) (power : S₃≤B*n*d^2) :
    let p := d/n
    16*n*R^2*p^2≤16*A^2*n/d^4 ∧ n*R^3*p^3≤A^3*n/d^6 ∧
    n*((p*R)^3/3+p^2*R/2)+k*p^2*R^2/2≤A^3*n/d^6/3+A/d/2+B*A^2*n/d^8/2 ∧
    n*p^2/2*(2*R+E)≤((2*A+D)/2)/d ∧
    n*p^2/2*(16*p*f*S₃)≤8*B^2*d ∧
    k/n*M₁≤B^2*n/d^5 := by
  let p := d/n
  have pn : 0≤p := div_nonneg dp.le np.le
  have prices : p*R≤A/d^2 := (mul_le_mul_of_nonneg_left rank pn).trans_eq (by dsimp [p]; field_simp; ring)
  have r₂ := pow_le_pow_left₀ (mul_nonneg pn Rn) prices 2
  have r₃ := pow_le_pow_left₀ (mul_nonneg pn Rn) prices 3
  have first := mul_le_mul_of_nonneg_left r₂ (by positivity : 0≤16*n)
  have second := mul_le_mul_of_nonneg_left r₃ np.le
  have ret := mul_le_mul budget r₂ (sq_nonneg _) (by positivity)
  have linear := mul_le_mul_of_nonneg_left prices (mul_nonneg np.le pn)
  have epay := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left rank (by norm_num : (0:ℝ)≤2)) cap)
    (by positivity : 0≤n*p^2/2)
  have mass := mul_le_mul rows power s₃ (by positivity)
  have pay := mul_le_mul_of_nonneg_left mass (by positivity : 0≤8*n*p^3)
  have seed := mul_le_mul budget ordinary o₁ (by positivity)
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · calc 16*n*R^2*(d/n)^2 = 16*n*(p*R)^2 := by dsimp [p]; ring
         _ ≤ _ := first
         _ = _ := by field_simp; ring
  · calc n*R^3*(d/n)^3 = n*(p*R)^3 := by dsimp [p]; ring
         _ ≤ _ := second
         _ = _ := by field_simp; ring
  · have hh : n*(d/n*R)^3 ≤ A^3*n/d^6 := second.trans_eq (by field_simp; ring)
    have hl : n*(d/n)^2*R≤A/d := by
      calc n*(d/n)^2*R = (n*p)*(p*R) := by dsimp [p]; ring
           _ ≤ _ := linear
           _ = _ := by dsimp [p]; field_simp; ring
    have hr : k*(d/n)^2*R^2≤B*A^2*n/d^8 := by
      calc k*(d/n)^2*R^2 = k*(p*R)^2 := by dsimp [p]; ring
           _ ≤ _ := ret
           _ = _ := by field_simp; ring
    linarith only [hh,hl,hr]
  · exact epay.trans_eq (by dsimp [p]; field_simp; ring)
  · calc n*(d/n)^2/2*(16*(d/n)*f*S₃) = (8*n*p^3)*(f*S₃) := by dsimp [p]; ring
         _ ≤ _ := pay
         _ = _ := by dsimp [p]; field_simp; ring
  · calc k/n*M₁ = k*M₁/n := by ring
         _ ≤ _ := div_le_div_of_nonneg_right seed np.le
         _ = _ := by field_simp; ring

end GTAll.Quenched
