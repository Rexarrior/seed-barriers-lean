import GTAll.NormalizedEntry
namespace GTAll.Energy
open Finset

/-- The endpoint normalization price in the original cubic component
budget. Multiplication by the actual squared coefficient and division
by the noise variance may be performed after this deterministic bound. -/
theorem normalization_cubic_price {C : Type*} [Fintype C] [DecidableEq C]
    (z : C → ℕ) (seed : Finset C) (h : ℕ) {p D : ℝ} (pn : 0≤p) (p1 : p<1)
    (size : ∀ c,(z c:ℝ)≤D) (inverse : ∀ c,(survivalFactor p (z c) h)⁻¹≤2) :
    let s c := survivalFactor p (z c) h
    let a c := if c∈seed then 0 else (z c:ℝ)*(1/s c-1)
    (∑ c,(1-s c)*s c*(a c)^2)≤(2*(h:ℝ)*p*D)^2*((h:ℝ)*p)*(∑ c,(z c:ℝ)^3) := by
  intro s a
  rw [mul_sum]
  apply sum_le_sum
  intro c _
  have sp : 0<s c := pow_pos (sub_pos.mpr p1) _
  have s1 : s c≤1 := pow_le_one₀ (sub_nonneg.mpr p1.le) (by linarith : 1-p≤1)
  have z0 : 0≤(z c:ℝ) := Nat.cast_nonneg _
  have h0 : 0≤(h:ℝ) := Nat.cast_nonneg _
  have dp := z0.trans (size c)
  have q := (one_row_hit_cost pn p1.le (z c*h)).2
  change 1-s c≤_ at q
  push_cast at q
  have inv0 : 0≤1/s c-1 := sub_nonneg.mpr ((one_le_div sp).mpr s1)
  have denom : 1/s c-1=(1-s c)*(s c)⁻¹ := by field_simp [sp.ne']
  have diff : 1/s c-1≤2*(h:ℝ)*p*D := by
    rw [denom]
    apply (mul_le_mul q (inverse c) (inv_nonneg.mpr sp.le) (by positivity)).trans
    calc p*((z c:ℝ)*h)*2=2*(h:ℝ)*p*(z c:ℝ) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (size c) (by positivity)
  by_cases member : c∈seed
  · simp only [a,if_pos member,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,mul_zero]
    positivity
  · simp only [a,if_neg member,mul_pow]
    have left := mul_le_mul q s1 sp.le (by positivity)
    have right := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ inv0 diff 2) (sq_nonneg (z c:ℝ))
    exact (mul_le_mul left right (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by positivity)).trans_eq (by ring)
end GTAll.Energy
