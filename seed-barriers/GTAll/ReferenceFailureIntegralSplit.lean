import GTAll.ReferenceEnvironmentData
namespace GTAll.Quenched
open MeasureTheory

/-- Integrating failure of two seed tests and the complement of an
environment event charges each contribution only once. -/
theorem integrated_seed_failure_split {Ω : Type*} [MeasurableSpace Ω] [Countable Ω]
    [MeasurableSingletonClass Ω] (P : Measure Ω) [IsProbabilityMeasure P] (G : Set Ω)
    (fail profile : Ω → ℝ) (a : ℝ) (an : 0≤a)
    (fb : ∀ z,0≤fail z ∧ fail z≤1) (pb : ∀ z,0≤profile z ∧ profile z≤1)
    (on : ∀ z∈G,fail z≤a+profile z) :
    (∫ z,fail z ∂P)≤a+(∫ z in G,profile z ∂P)+P.real Gᶜ := by
  have int (f : Ω→ℝ) (b : ∀ z,0≤f z ∧ f z≤1) : Integrable f P :=
    (integrable_const (1:ℝ)).mono' (measurable_of_countable f).aestronglyMeasurable
      (.of_forall fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (b z).1]; exact (b z).2)
  have fi := int fail fb
  have pi := int profile pb
  have cheap : (∫ z in G,fail z ∂P)≤a+(∫ z in G,profile z ∂P) := by
    calc _ ≤ ∫ z in G,a+profile z ∂P := integral_mono_ae fi.integrableOn
             ((integrable_const _).add pi.integrableOn) ((ae_restrict_mem G.to_countable.measurableSet).mono on)
         _ ≤ _ := by rw [integral_add (integrable_const _) pi.integrableOn,setIntegral_const,smul_eq_mul]
                     exact add_le_add_right (mul_le_of_le_one_left an measureReal_le_one) _
  have rest : (∫ z in Gᶜ,fail z ∂P)≤P.real Gᶜ := by
    calc _ ≤ ∫ _ in Gᶜ,(1:ℝ) ∂P := integral_mono fi.integrableOn (integrable_const _) (fun z => (fb z).2)
         _ = _ := by simp
  rw [←integral_add_compl G.to_countable.measurableSet fi]
  exact add_le_add cheap rest
end GTAll.Quenched
