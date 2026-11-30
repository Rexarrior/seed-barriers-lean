import GTAll.QueueProfileUniform
import GTAll.QueueSampleProfileIdentity

namespace GTAll.Quenched
open Finset MeasureTheory GTAll.Marks GTAll.Clocks GTAll.Path
open Classical
local instance queueManuscriptProfileSpace {n : ℕ} : MeasurableSpace (Finset (Fin n)) := ⊤
local instance queueManuscriptProfileDiscrete {n : ℕ} : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩
attribute [local irreducible] ordinaryPower ordinaryBlock profileError

/-- The printed expected early profile bound on every subevent of the actual
component bands, hence on G itself. The exact budget may use all revealed
thresholds and components. Uses the original floor of B₀ n/d⁴. -/
theorem manuscript_early_profile {c B₀ C₀ : ℝ} (cp : 0<c) (Bp : 0<B₀) (Kp : 0≤C₀) :
    ∃ C>0,∀ (n N : ℕ) (nz : 0<n) (ν : Measure ℕ) [IsProbabilityMeasure ν]
      (μ : Measure Bool) [IsProbabilityMeasure μ] {d : ℝ},1≤d → μ.real {true}=d/n → d/n≤1 →
      ∀ (k : (Fin n → ℕ) × (Address N (Fin n) → Bool) → ℕ) (kn : ∀ z,k z≤n)
        (A : Set ((Fin n → ℕ) × (Address N (Fin n) → Bool))),
      let H := ⌊B₀*n/d^4⌋₊
      let P := (Measure.pi (fun _ : Fin n => ν)).prod (Measure.pi (fun _ : Address N (Fin n) => μ))
      let G (z : (Fin n → ℕ) × (Address N (Fin n) → Bool)) := (graph z.2).induce {v | z.1 v=1}
      let F (z) := ∫ S,running (profileError (ordinaryBlock z.1 (G z)) (d/n) ((k z:ℝ)/n) S) H
        ∂seeds (k z) (by simpa only [Fintype.card_fin] using kn z)
      (∀ z∈A,|(d*(1-(Fintype.card (Ordinary z.1):ℝ)*(d/n)))-c|≤c/8 ∧
        ordinaryPower (G z) 2≤2*n/c ∧ ordinaryPower (G z) 3≤2*n*d^2/c^3 ∧ (k z:ℝ)≤C₀*n/d^4) →
      (∫ z in A,F z ∂P)≤C*(Real.sqrt n/d+n/d^5+1) := by
  let B := max (max B₀ C₀) (max (2/c) (2/c^3))
  have B₁ : B₀≤B := (le_max_left B₀ C₀).trans (le_max_left _ _)
  have B₂ : C₀≤B := (le_max_right B₀ C₀).trans (le_max_left _ _)
  have B₃ : 2/c≤B := (le_max_left _ _).trans (le_max_right _ _)
  have B₄ : 2/c^3≤B := (le_max_right _ _).trans (le_max_right _ _)
  have ap : 0<7*c/8 := by positivity
  obtain ⟨C,Cp,est⟩ := uniform_original_profile ap (Kp.trans B₂)
  refine ⟨C,Cp,?_⟩
  intro n N nz ν _ μ _ d d1 edge p1 k kn A
  dsimp only
  intro band
  have np : 0<(n:ℝ) := by exact_mod_cast nz
  have dp := zero_lt_one.trans_le d1
  have room := (Nat.floor_le (by positivity : 0≤B₀*n/d^4)).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right B₁ np.le) (pow_nonneg dp.le 4))
  apply est n N _ nz ν μ d1 edge p1 room k kn A
  · intro z hz
    have raw := (abs_le.mp (band z hz).1).1
    rw [edge,div_le_iff₀ dp]
    linarith only [raw]
  · intro z hz
    obtain ⟨_,two,three,budget⟩ := band z hz
    refine ⟨?_,?_,?_⟩
    · rw [div_le_iff₀ np]
      exact budget.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right B₂ np.le)
        (pow_nonneg dp.le 4)).trans_eq (by ring))
    · exact two.trans ((show 2*(n:ℝ)/c=(2/c)*n by ring).le.trans (mul_le_mul_of_nonneg_right B₃ np.le))
    · exact three.trans ((show 2*(n:ℝ)*d^2/c^3=(2/c^3)*n*d^2 by ring).le.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right B₄ np.le) (sq_nonneg d)))

end GTAll.Quenched
