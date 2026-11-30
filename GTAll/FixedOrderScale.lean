import GTAll.FixedOrderTaylor
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace GTAll.FixedOrder
open Set

noncomputable def radius (k : ℕ) (b f : ℝ) :=
  (((k+1).factorial : ℝ)*b/f) ^ (((k+1 : ℕ) : ℝ)⁻¹)

theorem radius_spec (k : ℕ) {b f : ℝ} (hb : 0 < b) (hf : 0 < f) :
    0 < radius k b f ∧ f*(radius k b f)^(k+1) = (k+1).factorial*b := by
  have h : 0 < ((k+1).factorial : ℝ)*b/f := by positivity
  refine ⟨Real.rpow_pos_of_pos h _,?_⟩
  rw [radius, Real.rpow_inv_natCast_pow h.le (Nat.succ_ne_zero k)]
  field_simp

noncomputable def cap (k : ℕ) (T : ℝ) := 1+T+T^(k+2)+T^(k+3)

/-- x is the scaled coordinate z/r; u and v are the two errors after removal of
    the first nonzero Taylor monomial. Their bounds keep the factor b even as b → 0. -/
theorem scaled_errors {k : ℕ} {T r e b f M x : ℝ} {F : ℝ → ℝ}
    (h : Jet k (T*r) b f M F) (hr : 0 < r) (hb : 0 < b)
    (he : 0 ≤ e) (hrpow : f*r^(k+1) = (k+1).factorial*b)
    (hMe : M*r = e*f) (hx : x ∈ Icc 0 T) :
    let m : ℝ := (k+2 : ℕ)
    ∃ u v : ℝ,
      F (r*x) = (1-b)*(r*x)+b*r*x^(k+2)/m+u ∧
      iteratedDerivWithin 1 F (Icc 0 (T*r)) (r*x) = 1-b+b*x^(k+1)+v ∧
      |u| ≤ b*r*e*cap k T ∧ |v| ≤ b*e*cap k T := by
  dsimp only
  have hz : r*x ∈ Icc 0 (T*r) := ⟨mul_nonneg hr.le hx.1,by
    simpa only [mul_comm T r] using mul_le_mul_of_nonneg_left hx.2 hr.le⟩
  have hT := hx.1.trans hx.2
  have hfac : (0:ℝ) < (k+1).factorial := by positivity
  have hm : (1:ℝ) ≤ (k+2 : ℕ) := by exact_mod_cast (show 1 ≤ k+2 by omega)
  have fn : (f*r^(k+1))/((k+1).factorial : ℝ) = b := by rw [hrpow]; field_simp
  have e1 : f*(r*x)^(k+1)/((k+1).factorial : ℝ) = b*x^(k+1) := by
    rw [← fn, mul_pow]; ring
  have e0 : f*(r*x)^(k+2)/((k+2).factorial : ℝ) = b*r*x^(k+2)/(k+2 : ℕ) := by
    rw [← fn, Nat.factorial_succ (k+1),Nat.cast_mul, mul_pow, pow_succ r]
    ring
  have b1 : M*(r*x)^(k+2)/((k+1).factorial : ℝ) = b*e*x^(k+2) := by
    rw [← fn, mul_pow, pow_succ r]
    linear_combination (r^(k+1)*x^(k+2)/((k+1).factorial : ℝ))*hMe
  have b0 : M*(r*x)^(k+3)/((k+2).factorial : ℝ) = b*r*e*x^(k+3)/(k+2 : ℕ) := by
    rw [← fn, Nat.factorial_succ (k+1),Nat.cast_mul, mul_pow, pow_succ r, pow_succ r]
    simp only [div_eq_mul_inv, mul_inv_rev]
    linear_combination (r^(k+1)*r*x^(k+3)*((k+1).factorial : ℝ)⁻¹*((k+2 : ℕ) : ℝ)⁻¹)*hMe
  have cap0 : x^(k+3) ≤ cap k T := by
    unfold cap
    linarith [pow_le_pow_left₀ hx.1 hx.2 (k+3), pow_nonneg hT (k+2)]
  have cap1 : x^(k+2) ≤ cap k T := by
    unfold cap
    linarith [pow_le_pow_left₀ hx.1 hx.2 (k+2), pow_nonneg hT (k+3)]
  have t0 := response_taylor h hz
  have t1 := first_taylor h hz
  rw [e0,b0] at t0
  rw [e1,b1] at t1
  refine ⟨F (r*x)-((1-b)*(r*x)+b*r*x^(k+2)/(k+2 : ℕ)),
    iteratedDerivWithin 1 F (Icc 0 (T*r)) (r*x)-(1-b+b*x^(k+1)),
    by ring,by ring,?_,?_⟩
  · exact t0.trans ((div_le_self (mul_nonneg (by positivity : 0 ≤ b*r*e) (pow_nonneg hx.1 (k+3))) hm).trans
        (mul_le_mul_of_nonneg_left cap0 (by positivity : 0 ≤ b*r*e)))
  · exact t1.trans (mul_le_mul_of_nonneg_left cap1 (by positivity : 0 ≤ b*e))

end GTAll.FixedOrder
