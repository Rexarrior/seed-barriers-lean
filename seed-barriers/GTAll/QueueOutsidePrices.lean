import GTAll.QueueSeedAbsoluteMoment

namespace GTAll.Quenched
open Finset MeasureTheory Real GTAll.Clocks
open Classical
variable {n : ℕ}
local instance queueOutsidePricesSpace : MeasurableSpace (Finset (Fin n)) := ⊤
local instance queueOutsidePricesDiscrete : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩

/-- Explicit normalized price of the outside seed count, using its actual
small complementary class and the exact sample without replacement. -/
theorem original_outside_seed_price (k : ℕ) (hk : k≤n) (L : Finset (Fin n)) {d B : ℝ}
    (np : 0<(n:ℝ)) (d1 : 1≤d) (bn : 0≤B) (budget : (k:ℝ)≤B*n/d^4)
    (ordinary : (Lᶜ.card:ℝ)≤B*n/d) :
    (∫ S : Finset (Fin n),|((L∩S).card:ℝ)-k*(L.card:ℝ)/n|
      ∂seeds k (by simpa only [Fintype.card_fin] using hk))≤B*sqrt n/d^2 := by
  have dp := zero_lt_one.trans_le d1
  have upper := mul_le_mul budget ordinary (Nat.cast_nonneg Lᶜ.card) (by positivity)
  have v : (k:ℝ)/n*Lᶜ.card≤B^2*(n/d^5) := by
    calc (k:ℝ)/n*Lᶜ.card = k*(Lᶜ.card:ℝ)/n := by ring
         _ ≤ _ := div_le_div_of_nonneg_right upper np.le
         _ = _ := by field_simp; ring
  have five := pow_le_pow_right₀ d1 (by decide : 4≤5)
  have pay := v.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left np.le (pow_pos dp _) five) (sq_nonneg B))
  have id : (B*sqrt n/d^2)^2=B^2*((n:ℝ)/d^4) := by
    rw [div_pow,mul_pow,sq_sqrt np.le]
    ring
  have raw := outside_seed_absolute_moment k (by simpa only [Fintype.card_fin] using hk) L
  simp only [Fintype.card_fin] at raw
  exact raw.trans ((sqrt_le_iff).mpr ⟨by positivity,pay.trans_eq id.symm⟩)

end GTAll.Quenched
