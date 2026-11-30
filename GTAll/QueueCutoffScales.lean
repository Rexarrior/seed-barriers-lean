import GTAll.QueueExactRankCap

namespace GTAll.Quenched

/-- The original seed-plus-column rank overflow costs order d⁵/n. Both
reserve margins here are n/d³. In particular the same charge suffices for
an environment-sensitive rank or a stopped queue observed before H. -/
theorem rank_overflow_scales {n d s₂ s₃ γ h B : ℝ} (np : 0<n) (d1 : 1≤d)
    (Bn : 0≤B) (_γn : 0≤γ) (_hn : 0≤h) (s₂n : 0≤s₂) (s₃n : 0≤s₃)
    (two : s₂≤B*n) (three : s₃≤B*n*d^2) (budget : γ≤B/d^4) (rank : h≤B*n/d^4) :
    h+(γ+(d/n)*h)*s₂+2*(n/d^3)≤(B+2*B^2+2)*(n/d^3) ∧
      (γ+16*(d/n)*h)*s₃/(n/d^3)^2≤17*B^2*(d^5/n) := by
  have dp := zero_lt_one.trans_le d1
  have pn := div_nonneg dp.le np.le
  have diff := pow_le_pow_right₀ d1 (by decide : 3≤4)
  have g₀ : B/d^4≤B/d^3 := div_le_div_of_nonneg_left Bn (pow_pos dp 3) diff
  have hr : h≤B*(n/d^3) := rank.trans ((div_le_div_of_nonneg_left (mul_nonneg Bn np.le) (pow_pos dp _) diff).trans_eq (by ring))
  have contact : d/n*h≤B/d^3 := (mul_le_mul_of_nonneg_left rank pn).trans_eq (by field_simp; ring)
  have lim := (add_le_add (budget.trans g₀) contact)
  have mass := mul_le_mul lim two s₂n (by positivity)
  have var := mul_le_mul (add_le_add (budget.trans g₀)
    (mul_le_mul_of_nonneg_left contact (by norm_num : (0:ℝ)≤16))) three s₃n (by positivity)
  have id : 16*(d/n)*h=16*(d/n*h) := by ring
  constructor
  · rw [show (B/d^3+B/d^3)*(B*n)=(2*B^2)*(n/d^3) by ring] at mass
    exact (add_le_add_right (add_le_add hr mass) _).trans_eq (by ring)
  · rw [id]
    apply (div_le_div_of_nonneg_right var (sq_nonneg _)).trans_eq
    field_simp
    ring

end GTAll.Quenched
