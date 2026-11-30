import GTAll.SeedContacts

namespace GTAll.Quenched
open Finset MeasureTheory GTAll.Clocks
open Classical
variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C]
local instance referenceSeededPowerSpace : MeasurableSpace (Finset V) := ⊤
local instance referenceSeededPowerDiscrete : DiscreteMeasurableSpace (Finset V) := ⟨fun _ => trivial⟩

/-- Expected power sum deleted by a uniform fixed-size seed set. At j=3
this charges the missing cubic mass in the conditional Gaussian variance to
the fourth component power, allowing the budget to be chosen after the
component environment is fixed. -/
theorem expected_seeded_power (k : ℕ) (hk : k≤Fintype.card V) (A : C → Finset V) (j : ℕ) :
    (∫ S,∑ c,if S∈seedHit (A c) then ((A c).card:ℝ)^j else 0 ∂seeds k hk)≤
      ((k:ℝ)/Fintype.card V)*∑ c,((A c).card:ℝ)^(j+1) := by
  let μ := seeds k hk
  rw [integral_finset_sum _ (fun _ _ => Integrable.of_finite),mul_sum]
  apply sum_le_sum
  intro c _
  let a : ℝ := (A c).card
  change (∫ S,(seedHit (A c)).indicator (fun _ => a^j) S ∂μ)≤_
  rw [integral_indicator MeasurableSet.of_discrete,setIntegral_const,smul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (seed_hit_union k hk (A c)) (pow_nonneg (Nat.cast_nonneg (A c).card : 0≤a) j)).trans_eq
    (by rw [pow_succ]; ring)

end GTAll.Quenched
