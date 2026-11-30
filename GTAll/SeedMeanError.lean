import GTAll.SeedContacts
import GTAll.HitPolynomial

namespace GTAll.Quenched
open Finset MeasureTheory ProbabilityTheory GTAll.Clocks
open Classical
variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C]
local instance seedMeanErrorFinsetSpace : MeasurableSpace (Finset V) := ⊤
local instance seedMeanErrorFinsetDiscrete : DiscreteMeasurableSpace (Finset V) := ⟨fun _ => trivial⟩

/-- Exact-sampling deficit of the one-component union bound. -/
theorem seed_hit_deficit (k : ℕ) (hk : k≤Fintype.card V) (A : Finset V) :
    let γ : ℝ := k/(Fintype.card V:ℝ)
    0≤γ*A.card-(seeds k hk).real (seedHit A) ∧
      γ*A.card-(seeds k hk).real (seedHit A)≤γ^2*A.card^2/2 := by
  let γ : ℝ := k/(Fintype.card V:ℝ)
  let μ := seeds k hk
  have pos : 0≤γ := by dsimp [γ]; positivity
  refine ⟨sub_nonneg.mpr (seed_hit_union k hk A),?_⟩
  induction A using Finset.induction_on with
  | empty => simp [seedHit]
  | @insert w A fresh ih =>
    have id : seedHit (insert w A)=seedHit {w}∪seedHit A := by
      ext S; simp [seedHit,Finset.disjoint_insert_right]; tauto
    have one : μ.real (seedHit {w})=γ := by
      have eq : seedHit ({w} : Finset V)={S | w∈S} := by ext S; simp [seedHit]
      rw [eq]; exact uniform_seed_marginal k hk w
    have comb := measureReal_union_add_inter (μ:=μ) (s:=seedHit {w}) (t:=seedHit A) MeasurableSet.of_discrete
    have corr := disjoint_seed_hits k hk {w} A (by simpa using fresh)
    change μ.real (seedHit {w}∩seedHit A)≤μ.real (seedHit {w})*μ.real (seedHit A) at corr
    rw [one] at comb corr
    have bound := corr.trans (mul_le_mul_of_nonneg_left (seed_hit_union k hk A) pos)
    rw [id,card_insert_of_not_mem fresh,Nat.cast_succ]
    change γ*(A.card+1)-μ.real (seedHit {w}∪seedHit A)≤_
    nlinarith only [ih,bound,comb,sq_nonneg γ]

theorem seeded_mean_bias (k : ℕ) (hk : k≤Fintype.card V) (A : C → Finset V) :
    let γ : ℝ := k/(Fintype.card V:ℝ)
    let μ := seeds k hk
    let F (S : Finset V) := ∑ c,seedContribution (A c) S
    0≤γ*(∑ c : C,((A c).card:ℝ)^2)-(∫ S,F S ∂μ) ∧
      γ*(∑ c : C,((A c).card:ℝ)^2)-(∫ S,F S ∂μ) ≤ γ^2*(∑ c : C,((A c).card:ℝ)^3)/2 := by
  let γ : ℝ := k/(Fintype.card V:ℝ)
  let μ := seeds k hk
  let D (c : C) := ((A c).card:ℝ)*(γ*(A c).card-μ.real (seedHit (A c)))
  have I (c) : (∫ S,seedContribution (A c) S ∂μ)=((A c).card:ℝ)*μ.real (seedHit (A c)) := by
    change (∫ S,(seedHit (A c)).indicator (fun _ => ((A c).card:ℝ)) S ∂μ)=_
    rw [integral_indicator MeasurableSet.of_discrete,setIntegral_const]; simp [mul_comm]
  have representation : γ*(∑ c : C,((A c).card:ℝ)^2)-(∫ S,∑ c,seedContribution (A c) S ∂μ)=∑ c,D c := by
    rw [mul_sum,integral_finset_sum _ (fun c _ => Integrable.of_finite),←sum_sub_distrib]
    apply sum_congr rfl; intro c _; rw [I]; dsimp only [D]; ring
  dsimp only
  rw [representation]
  constructor
  · exact sum_nonneg (fun c _ => mul_nonneg (Nat.cast_nonneg _) (seed_hit_deficit k hk (A c)).1)
  · rw [mul_sum,Finset.sum_div]; apply sum_le_sum; intro c _
    exact (mul_le_mul_of_nonneg_left (seed_hit_deficit k hk (A c)).2 (Nat.cast_nonneg _)).trans_eq (by ring)

/-- Mean contact mass that disappears from the later independent columns
    when the exact uniformly sampled seed components are excluded. -/
theorem removed_contact_mass (k : ℕ) (hk : k≤Fintype.card V) (A : C → Finset V) (h : ℕ)
    {p : ℝ} (hp : 0≤p) (one : p≤1) :
    let μ := seeds k hk
    (∫ S,∑ c,seedContribution (A c) S*(1-(1-p)^(h*(A c).card)) ∂μ) ≤
      (k/(Fintype.card V:ℝ))*p*h*(∑ c : C,((A c).card:ℝ)^3) := by
  let μ := seeds k hk
  let γ : ℝ := k/(Fintype.card V:ℝ)
  dsimp only
  rw [integral_finset_sum _ (fun c _ => Integrable.of_finite),mul_sum]
  apply sum_le_sum; intro c _
  let Z : ℝ := (A c).card
  let hit := 1-(1-p)^(h*(A c).card)
  have nn : 0≤hit := sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr one) (by linarith))
  have ah := (hit_polynomial hp one (h*(A c).card)).1
  have eq : (∫ S,seedContribution (A c) S ∂μ)=Z*μ.real (seedHit (A c)) := by
    rw [show seedContribution (A c)=(seedHit (A c)).indicator (fun _ => Z) by rfl,
      integral_indicator MeasurableSet.of_discrete,setIntegral_const]; simp [mul_comm]
  rw [integral_mul_const,eq]
  have left := mul_le_mul_of_nonneg_left (seed_hit_union k hk (A c)) (show 0≤Z by positivity)
  have bound := mul_le_mul left ah nn (by dsimp [Z,γ]; positivity)
  push_cast at bound
  exact bound.trans_eq (by dsimp only [Z,γ]; ring)

end GTAll.Quenched
