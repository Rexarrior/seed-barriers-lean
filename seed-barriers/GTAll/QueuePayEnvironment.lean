import GTAll.QueueIntegratedProfile

namespace GTAll.Quenched
open MeasureTheory

/-- Integration of the actual conditional prices on the original environment
event. The coefficient of the profile multiplies its restricted expectation
and no inverse of the mask probability is introduced. -/
theorem integrate_queue_environment {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (G : Set Ω) (mg : MeasurableSet G)
    (X Y : Ω → ℝ) {w a b t m : ℝ} (wp : 0<w) (tn : 0≤t) (an : 0≤a) (bn : 0≤b)
    (ix : IntegrableOn X G P) (iy : IntegrableOn Y G P)
    (each : ∀ z∈G,X z≤t+(a+b*Y z)/w) (profile : (∫ z in G,Y z ∂P)≤m) :
    (∫ z in G,X z ∂P)≤t+(a+b*m)/w := by
  have ub := integral_mono_ae ix ((integrable_const t).add (((integrable_const a).add (iy.const_mul b)).div_const w))
    ((ae_restrict_iff' mg).mpr (Filter.Eventually.of_forall each))
  let A : Ω → ℝ := fun _ => a
  let Y' : Ω → ℝ := fun z => b * Y z
  change (∫ x in G, X x ∂P) ≤ ∫ x in G, t + (A + Y') x / w ∂P at ub
  rw [integral_add (integrable_const t) (((integrable_const a).add (iy.const_mul b)).div_const w),
    integral_div] at ub
  have add : (∫ x in G, (A + Y') x ∂P) = (∫ x in G, a ∂P) + ∫ x in G, b*Y x ∂P :=
    integral_add (integrable_const a) (iy.const_mul b)
  rw [add,integral_const_mul,setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul] at ub
  exact ub.trans (add_le_add (mul_le_of_le_one_left tn measureReal_le_one)
    (div_le_div_of_nonneg_right (add_le_add (mul_le_of_le_one_left an measureReal_le_one)
      (mul_le_mul_of_nonneg_left profile bn)) wp.le))

end GTAll.Quenched
