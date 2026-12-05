import GTAll.QuenchedObservedPhysicalPhasePrice
namespace GTAll.Service
open Finset MeasureTheory Real GTAll.Quenched GTAll.Marks GTAll.ERCenter GTAll.Energy GTAll.Clocks GTAll.Revealment ProbabilityTheory
open Classical
attribute [local instance 2000] frozenFourierFinEq
attribute [local instance] fourierExactMeas fourierExactDisc
attribute [local irreducible] printedPhysicalScalar selectedCenter projectedCoefficients wordReferenceLaw

private theorem real_probability_integral_le_four {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Ω → ℝ) (cap : ∀ x,F x≤4) : (∫ x,F x ∂μ)≤4 := by
  by_cases i : Integrable F μ
  · exact (integral_mono i (integrable_const (4:ℝ)) cap).trans_eq (by simp)
  · simp only [integral_undef i]; norm_num

private theorem unit_observable_square {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℂ) (fb : ∀ x,‖f x‖≤1) (γ : ℂ) (gb : ‖γ‖≤1) :
    ‖(∫ x,f x ∂μ)-γ‖^2≤4 := by
  have m : ‖∫ x,f x ∂μ‖≤1 := (norm_integral_le_integral_norm _).trans
    ((integral_mono Integrable.of_finite (integrable_const (1:ℝ)) fb).trans_eq (by simp))
  have d : ‖(∫ x,f x ∂μ)-γ‖≤2 := (norm_sub_le ..).trans (by linarith only [m,gb])
  exact (pow_le_pow_left₀ (norm_nonneg _) d 2).trans_eq (by norm_num)

/-- The unconditional range controls discarded projections uniformly even
for the empty private mask. -/
theorem observed_physical_mean_square_ranges {n : ℕ} (k : Fin (n+1)) (e : ReferenceInput n)
    (μ : Measure Bool) [IsProbabilityMeasure μ] (ord scan : Equiv.Perm (Fin n))
    (walk : ∀ r : Fin n → ℕ,∀ H : SimpleGraph (Ordinary r),H.ConnectedComponent → Fin n → Equiv.Perm (Fin n))
    (d q c B J K₀ C_A a₀ C₀ C_m t : ℝ) (γ : ℂ) (gb : ‖γ‖≤1) :
    observedPhysicalPhaseError k e μ ord scan walk d q c B J K₀ C_A a₀ C₀ C_m t γ∈Set.Icc (0:ℝ) 4 ∧
      ‖observedProjectedReferenceMean k e μ ord scan walk d q c B K₀ C_A a₀ C₀ C_m t-γ‖^2≤4 := by
  haveI {k : ℕ} (valid : k≤n) : IsProbabilityMeasure (fixedSeedLaw valid) := by unfold fixedSeedLaw; infer_instance
  constructor
  · unfold observedPhysicalPhaseError
    dsimp only
    refine ⟨integral_nonneg (fun _ => integral_nonneg (fun _ => sq_nonneg _)),?_⟩
    apply real_probability_integral_le_four
    intro ω
    apply real_probability_integral_le_four
    intro b
    apply unit_observable_square _ _ _ γ gb
    intro S
    simp [unitPhase,Complex.norm_exp]
  · unfold observedProjectedReferenceMean
    dsimp only
    apply unit_observable_square _ _ _ γ gb
    intro S
    split
    · exact norm_charFun_le_one ..
    · simp
end GTAll.Service
