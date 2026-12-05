import GTAll.DeadlineSeedBudget
import GTAll.ConvergeCountMixture

namespace GTAll.Quenched
open Finset MeasureTheory ProbabilityTheory GTAll.Clocks
open Classical
variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
local instance rankSeedSpace : MeasurableSpace (Finset V) := ⊤
local instance rankSeedDiscrete : DiscreteMeasurableSpace (Finset V) := ⟨fun _ => trivial⟩

omit [Fintype V] [DecidableEq V] [DecidableEq C] in
/-- The mean component mass conditional on a single exact seed set never
exceeds its actual time-zero mass plus the unseeded one-contact union bound. -/
theorem queue_component_mean_upper (A : C → Finset V) (S : Finset V) (h : ℕ) {p : ℝ} (hp : 0≤p) (h1 : p≤1) :
    componentMean A p S h≤(∑ c,seedContribution (A c) S)+p*h*∑ c,((A c).card:ℝ)^2 := by
  unfold componentMean
  rw [mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro c _
  by_cases hit : S∈seedHit (A c)
  · rw [if_pos hit]
    simp only [seedContribution,if_pos hit]
    exact le_add_of_nonneg_right (by positivity)
  · rw [if_neg hit]
    simp only [seedContribution,if_neg hit,zero_add]
    have bound := mul_le_mul_of_nonneg_left (hit_polynomial hp h1 (h*(A c).card)).1 (Nat.cast_nonneg (A c).card)
    push_cast at bound
    exact bound.trans_eq (by ring)

/-- One-sided overflow of time-zero mass relative to the simple seed union
bound. This is under the exact uniform k-subset law on the actual partition. -/
theorem seed_mass_overflow (k : ℕ) (hk : k≤Fintype.card V) (A : C → Finset V)
    (disj : ∀ c d,c≠d → Disjoint (A c) (A d)) {t : ℝ} (tp : 0<t) :
    let γ : ℝ := k/(Fintype.card V:ℝ)
    let F (S : Finset V) := ∑ c,seedContribution (A c) S
    (seeds k hk).real {S | γ*(∑ c,((A c).card:ℝ)^2)+t≤F S} ≤ γ*(∑ c,((A c).card:ℝ)^3)/t^2 := by
  let μ := seeds k hk
  let F (S : Finset V) := ∑ c,seedContribution (A c) S
  let E := ∫ S,F S ∂μ
  let γ : ℝ := k/(Fintype.card V:ℝ)
  have lp : MemLp F 2 μ := (memLp_two_iff_integrable_sq
    (measurable_of_countable _).aestronglyMeasurable).mpr Integrable.of_finite
  have bias := (seeded_mean_bias k hk A).1
  change 0≤γ*(∑ c,((A c).card:ℝ)^2)-E at bias
  have sub : {S | γ*(∑ c,((A c).card:ℝ)^2)+t≤F S}⊆{S | t≤|F S-E|} := by
    intro S incl
    change _≤F S at incl
    exact (show t≤F S-E by linarith only [bias,incl]).trans (le_abs_self _)
  have bound := meas_ge_le_variance_div_sq lp tp
  apply (measureReal_mono (μ:=μ) sub).trans
  apply ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (div_nonneg (variance_nonneg _ _) (sq_nonneg _))).mp bound).trans
  exact div_le_div_of_nonneg_right (seeded_mass_variance k hk A disj) (sq_nonneg _)

end GTAll.Quenched
