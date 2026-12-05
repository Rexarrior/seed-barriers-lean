import GTAll.OriginalPhaseEnergy
import GTAll.EmptyMaskEndpoint

namespace GTAll.Service
open MeasureTheory GTAll.Revealment

/-- Conditional energies enter the final environment average only on the
    passing branch. This outer step requires a nonnegative *common*
    bound. No sign condition on the finite-environment expression in the
    empty branch appears anywhere. -/
theorem average_passing_energy {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (passes : Ω → Prop) (energy finiteBound : Ω → ℝ)
    {bound : ℝ} (pos : 0≤bound) (ie : Integrable energy μ)
    (localEstimate : ∀ᵐ ω ∂μ,passes ω → energy ω≤finiteBound ω)
    (scales : ∀ᵐ ω ∂μ,passes ω → finiteBound ω≤bound)
    (empty : ∀ᵐ ω ∂μ,¬passes ω → energy ω=0) :
    (∫ ω,energy ω ∂μ)≤bound := by
  have each : energy ≤ᵐ[μ] fun _ => bound := by
    filter_upwards [localEstimate,scales,empty] with ω h l z
    by_cases someSeed : passes ω
    · exact (h someSeed).trans (l someSeed)
    · simpa only [z someSeed] using pos
  simpa using integral_mono_ae ie (integrable_const bound) each

/-- The scaled upper bound of Section 6 is nonnegative for a
    nonnegative failure tolerance, including globally empty masks. -/
theorem scaled_passing_energy {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (passes : Ω → Prop) (energy finiteBound : Ω → ℝ)
    (n : ℕ) {ℓ η C : ℝ} (nc : 0≤C) (ne : 0≤η) (ie : Integrable energy μ)
    (localEstimate : ∀ᵐ ω ∂μ,passes ω → energy ω≤finiteBound ω)
    (scales : ∀ᵐ ω ∂μ,passes ω → finiteBound ω≤C*(ℓ^2+(n:ℝ)^2*η))
    (empty : ∀ᵐ ω ∂μ,¬passes ω → energy ω=0) :
    (∫ ω,energy ω ∂μ)≤C*(ℓ^2+(n:ℝ)^2*η) :=
  average_passing_energy μ passes energy finiteBound
    (mul_nonneg nc (add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) ne))) ie localEstimate scales empty

end GTAll.Service
