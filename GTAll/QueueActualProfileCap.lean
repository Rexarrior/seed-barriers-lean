import GTAll.DeadlineWordCertification

namespace GTAll.Service
open Finset GTAll.Quenched GTAll.Path GTAll.Marks GTAll.Revealment
open Classical
variable {V C : Type*} [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C]

/-- Upper and lower bounds for the original conditional ordinary mass. The
upper bound uses the realized terminal mass once, since every seeded
component is already entered in the initial word. -/
theorem word_mass_dominates_seed_mean (M : Model V C) (seeded : Finset C) {p : ℝ} (hp : 0≤p) (p1 : p≤1)
    (f h : ℕ) (w : PhysicalCell V f (Fintype.card V) → Bool) :
    let z (c : C) := (members M c).card
    let X := ordinaryMass z seeded f (wordColumns M w) f
    0≤expectedMass M seeded p h ∧ expectedMass M seeded p h≤(X:ℝ)+p*h*∑ c,(z c:ℝ)^2 := by
  let z (c : C) := (members M c).card
  let hits (c : C) := c∈seeded ∨ columnTime f (z c) ((wordColumns M w) c)≤f
  have gap : 0≤1-p := sub_nonneg.mpr p1
  have one : 1-p≤1 := sub_le_self _ hp
  constructor
  · apply sum_nonneg
    intro c _
    split_ifs
    · positivity
    · exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (pow_le_one₀ gap one))
  · change expectedMass M seeded p h≤(∑ c,if hits c then z c else 0 : ℕ)+p*h*∑ c,(z c:ℝ)^2
    unfold expectedMass
    rw [Nat.cast_sum,mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro c _
    by_cases hc : c∈seeded
    · have active : hits c := Or.inl hc
      simp only [if_pos hc,if_pos active]
      exact le_add_of_nonneg_right (by positivity)
    · simp only [if_neg hc]
      have hit := mul_le_mul_of_nonneg_left (hit_polynomial hp p1 (h*z c)).1 (Nat.cast_nonneg (z c) (α:=ℝ))
      push_cast at hit
      have add : 0≤((if hits c then z c else 0 : ℕ):ℝ) := Nat.cast_nonneg _
      change (z c:ℝ)*(1-(1-p)^(h*z c))≤_
      linarith only [add,show (z c:ℝ)*((h:ℝ)*z c*p)=p*h*(z c:ℝ)^2 by ring,hit]

/-- On the one terminal rank event, the profile-error cap is deterministic.
Its terms involve only the rank cutoff, the known second power, and the
deterministic envelope for the retained profile. -/
theorem original_word_profile_cap (M : Model V C) (seeded : Finset C) {p : ℝ} (hp : 0≤p) (p1 : p≤1)
    (f R : ℕ) (ρ : ℕ → ℝ) (K : ℝ) (w : PhysicalCell V f (Fintype.card V) → Bool)
    (rc : ∀ h≤f,|ρ h|≤K) :
    let z (c : C) := (members M c).card
    let X := ordinaryMass z seeded f (wordColumns M w) f
    f+X≤R → running (fun h => (h:ℝ)+expectedMass M seeded p h-ρ h) f≤
      R+p*f*(∑ c,(z c:ℝ)^2)+K := by
  let z (c : C) := (members M c).card
  let s₂ := ∑ c,(z c:ℝ)^2
  let X := ordinaryMass z seeded f (wordColumns M w) f
  dsimp only
  intro cap
  obtain ⟨h,hf,attain⟩ := running_attained (fun h => (h:ℝ)+expectedMass M seeded p h-ρ h) f
  rw [attain]
  obtain ⟨pos,bound⟩ := word_mass_dominates_seed_mean M seeded hp p1 f h w
  have hX : (h:ℝ)+X≤R := by exact_mod_cast (Nat.add_le_add_right hf X).trans cap
  have pf := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hf : (h:ℝ)≤f) hp)
    (show 0≤s₂ from sum_nonneg (fun _ _ => sq_nonneg _))
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (add_nonneg (Nat.cast_nonneg h) pos)]
  change (h:ℝ)+expectedMass M seeded p h+|ρ h|≤(R:ℝ)+p*f*s₂+K
  change expectedMass M seeded p h≤(X:ℝ)+p*h*s₂ at bound
  linarith only [bound,hX,pf,rc h hf]

end GTAll.Service
