import GTAll.DeadlineScalePayment

namespace GTAll.Quenched
open Real

/-- Uniform numerical payment of the column, two-hit, and higher threshold
tails at the manuscript levels n/(d³ℓ⁵) and n/(d⁴ℓ⁵). The column jump
uses the actual d²ℓ component maximum. -/
theorem discrete_bernstein_exponents {n d ℓ V₁ V₂ D c₁ c₂ C₁ C₂ C₃ : ℝ}
    (np : 0<n) (d1 : 1≤d) (l1 : 1≤ℓ) (p₁ : 0<c₁) (p₂ : 0<c₂)
    (v₁ : 0≤V₁) (v₂ : 0≤V₂) (D₀ : 0<D)
    (bound₁ : V₁≤C₁*n/d) (bound₂ : V₂≤C₂*n/d^4) (boundD : D≤C₃*d^2*ℓ) :
    let t := c₁*n/(d^3*ℓ^5)
    let b := c₂*n/(d^4*ℓ^5)
    let S := n/(d^5*ℓ^10)
    c₁^2/(2*(C₁+C₃*c₁/3))*S≤t^2/(2*(V₁+D*t/3)) ∧
    c₂^2/(2*(C₂+c₂/3))*S≤b^2/(2*(V₂+b/3)) ∧
    (3*c₂/16)*S≤3*b/16 := by
  have dp : 0<d := zero_lt_one.trans_le d1
  have lp : 0<ℓ := zero_lt_one.trans_le l1
  have C₁₀ : 0≤C₁ := by by_contra! neg; have := div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos neg np) dp; linarith
  have C₂₀ : 0≤C₂ := by by_contra! neg; have := div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos neg np) (pow_pos dp 4); linarith
  have C₃₀ : 0<C₃ := by by_contra! neg; have := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg neg (sq_nonneg d)) lp.le; linarith
  let t := c₁*n/(d^3*ℓ^5)
  let b := c₂*n/(d^4*ℓ^5)
  have tp : 0<t := by dsimp [t]; positivity
  have bp : 0<b := by dsimp [b]; positivity
  have jump : D*t≤C₃*c₁*n/d := by
    calc
      _ ≤ C₃*d^2*ℓ*t := mul_le_mul_of_nonneg_right boundD tp.le
      _ = (C₃*c₁*n/d)/ℓ^4 := by dsimp [t]; field_simp; ring
      _ ≤ _ := div_le_self (by positivity) (one_le_pow₀ l1)
  have j : b≤c₂*n/d^4 := by
    dsimp [b]; rw [←div_div]; exact div_le_self (by positivity) (one_le_pow₀ l1)
  have den₁ : 2*(V₁+D*t/3)≤2*((C₁+C₃*c₁/3)*n/d) := by
    have id : (C₁+C₃*c₁/3)*n/d=C₁*n/d+(C₃*c₁*n/d)/3 := by ring
    rw [id]; linarith only [bound₁,jump]
  have den₂ : 2*(V₂+b/3)≤2*((C₂+c₂/3)*n/d^4) := by
    have id : (C₂+c₂/3)*n/d^4=C₂*n/d^4+(c₂*n/d^4)/3 := by ring
    rw [id]; linarith only [bound₂,j]
  have S₄ : n/(d^5*ℓ^10)≤n/(d^4*ℓ^10) := by
    apply div_le_div_of_nonneg_left np.le (by positivity)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ d1 (by decide : 4≤5)) (pow_nonneg lp.le _)
  have S₃ : n/(d^5*ℓ^10)≤n/(d^4*ℓ^5) := by
    apply div_le_div_of_nonneg_left np.le (by positivity)
    exact mul_le_mul (pow_le_pow_right₀ d1 (by decide : 4≤5)) (pow_le_pow_right₀ l1 (by decide : 5≤10)) (pow_nonneg lp.le _) (pow_nonneg dp.le _)
  dsimp only
  refine ⟨?_,?_,?_⟩
  · apply le_trans _ (div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) den₁)
    apply le_of_eq; dsimp [t]; field_simp; ring
  · apply (mul_le_mul_of_nonneg_left S₄ (by positivity : 0≤c₂^2/(2*(C₂+c₂/3)))).trans
    apply le_trans _ (div_le_div_of_nonneg_left (sq_nonneg b) (by positivity) den₂)
    apply le_of_eq; dsimp [b]; field_simp; ring
  · exact (mul_le_mul_of_nonneg_left S₃ (by positivity : 0≤3*c₂/16)).trans_eq (by ring)

end GTAll.Quenched
