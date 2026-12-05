import GTAll.QueueIntegratedProfile

namespace GTAll.Quenched
open Finset MeasureTheory ProbabilityTheory GTAll.Marks GTAll.Clocks GTAll.Path
open Classical
local instance queueProfileUniformSpace {n : ℕ} : MeasurableSpace (Finset (Fin n)) := ⊤
local instance queueProfileUniformDiscrete {n : ℕ} : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩

/-- The printed order in eq:qc-profile, with a constant selected before the
population, environment event, or measurable exact seed budget. -/
theorem uniform_original_profile {a B : ℝ} (ap : 0<a) (Bp : 0≤B) :
    ∃ C>0,∀ (n N h : ℕ) (nz : 0<n) (ν : Measure ℕ) [IsProbabilityMeasure ν]
      (μ : Measure Bool) [IsProbabilityMeasure μ] {d : ℝ},1≤d → μ.real {true}=d/n → d/n≤1 →
      (h:ℝ)≤B*n/d^4 →
      ∀ (k : (Fin n → ℕ) × (Address N (Fin n) → Bool) → ℕ) (kn : ∀ z,k z≤n)
        (A : Set ((Fin n → ℕ) × (Address N (Fin n) → Bool))),
      let P := (Measure.pi (fun _ : Fin n => ν)).prod (Measure.pi (fun _ : Address N (Fin n) => μ))
      let G (z : (Fin n → ℕ) × (Address N (Fin n) → Bool)) := (graph z.2).induce {v | z.1 v=1}
      let F (z) := ∫ S,running (profileError (ordinaryBlock z.1 (G z)) (d/n) ((k z:ℝ)/n) S) h
        ∂seeds (k z) (by simpa only [Fintype.card_fin] using kn z)
      (∀ z∈A,a/d≤1-(Fintype.card (Ordinary z.1):ℝ)*μ.real {true}) →
      (∀ z∈A,(k z:ℝ)/n≤B/d^4 ∧ ordinaryPower (G z) 2≤B*n ∧ ordinaryPower (G z) 3≤B*n*d^2) →
      (∫ z in A,F z ∂P)≤C*(Real.sqrt n/d+n/d^5+1) := by
  let C := 1+B+2*B^3+B^2+32*B^3/a^5
  have C₀ : 0<C := by dsimp [C]; positivity
  refine ⟨C,C₀,?_⟩
  intro n N h nz ν _ μ _ d d1 edge p1 ranks k kn A
  dsimp only
  intro inside band
  have dp := zero_lt_one.trans_le d1
  have ub := original_profile_on_band n N h nz ν μ dp ap Bp edge p1 ranks k kn A inside band
  have small := div_le_div_of_nonneg_left (Nat.cast_nonneg n) (pow_pos dp 5)
    (pow_le_pow_right₀ d1 (by decide : 5≤6))
  have two : B^2/(2*d^2)≤B^2 := div_le_self (sq_nonneg _) (by nlinarith [(show (1:ℝ)≤d^2 from one_le_pow₀ d1)])
  have x := mul_le_mul_of_nonneg_left small (pow_nonneg Bp 3)
  have C₁ : B≤C := by dsimp [C]; linarith only [pow_nonneg Bp 3,sq_nonneg B,show 0≤32*B^3/a^5 by positivity]
  have C₂ : B^3/2+B^3+32*B^3/a^5≤C := by
    dsimp [C]; linarith only [Bp,pow_nonneg Bp 3,sq_nonneg B]
  have C₃ : B^2≤C := by dsimp [C]; linarith [show 0≤32*B^3/a^5 by positivity,pow_nonneg Bp 3]
  have left := mul_le_mul_of_nonneg_right C₁ (div_nonneg (Real.sqrt_nonneg n) dp.le)
  have mid := mul_le_mul_of_nonneg_right C₂ (div_nonneg (Nat.cast_nonneg n) (pow_pos dp 5).le)
  apply ub.trans
  have lowerOrder : B^3*n/d^6/2≤(B^3/2)*(n/d^5) := by
    exact (show B^3*n/d^6/2=B^3*((n:ℝ)/d^6)/2 by ring).le.trans
      ((div_le_div_of_nonneg_right x (by norm_num : (0:ℝ)≤2)).trans_eq (by ring))
  calc
    _ ≤ B*Real.sqrt n/d+(B^3/2)*((n:ℝ)/d^5)+B^3*n/d^5+B^2+32*B^3/a^5*((n:ℝ)/d^5) :=
      add_le_add_right (add_le_add (add_le_add_right (add_le_add_left lowerOrder _) _) two) _
    _ = B*(Real.sqrt n/d)+(B^3/2+B^3+32*B^3/a^5)*((n:ℝ)/d^5)+B^2 := by ring
    _ ≤ C*(Real.sqrt n/d)+C*((n:ℝ)/d^5)+C := add_le_add (add_le_add left mid) C₃
    _ = _ := by ring

end GTAll.Quenched
