import GTAll.ConditionOnOrdinaryCount
import Mathlib.MeasureTheory.Integral.Prod

namespace GTAll.Quenched
open MeasureTheory ProbabilityTheory

/-- Exact conditional expectation on an atom of the threshold count.
    The numerator integrates over the permitted label configurations
    and then over the independent graph coordinates. -/
theorem product_atom_integral {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure X) (Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (A : Set X) (f : X × Y → ℝ) (hf : Integrable f (P.prod Q)) :
    (∫ z,f z ∂cond (P.prod Q) (A ×ˢ Set.univ))=(P.real A)⁻¹*(∫ x in A,∫ y,f (x,y) ∂Q ∂P) := by
  have hie : Integrable f ((P.restrict A).prod Q) := by
    rw [Measure.restrict_prod_eq_prod_univ]; exact hf.restrict
  rw [ProbabilityTheory.cond,integral_smul_measure,ENNReal.toReal_inv,Measure.prod_prod,measure_univ,mul_one,
      ←Measure.restrict_prod_eq_prod_univ,integral_prod _ hie,smul_eq_mul]
  rfl

/-- If a count is attained with positive probability, uniform lower and
    upper bounds on its fibers survive averaging over all labels with that
    count. Positivity is explicit only for this two-sided conditional result. -/
theorem product_atom_interval {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure X) (Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (A : Set X) (mA : MeasurableSet A) (known : 0<P.real A) (f : X × Y → ℝ)
    (hf : Integrable f (P.prod Q)) {lo hi : ℝ}
    (fiber : ∀ x∈A,(∫ y,f (x,y) ∂Q)∈Set.Icc lo hi) :
    (∫ z,f z ∂cond (P.prod Q) (A ×ˢ Set.univ))∈Set.Icc lo hi := by
  rw [product_atom_integral P Q A f hf]
  have inA : ∀ᵐ x ∂P.restrict A,x∈A := ae_restrict_mem mA
  have each : ∀ᵐ x ∂P.restrict A,(∫ y,f (x,y) ∂Q)∈Set.Icc lo hi :=
    inA.mono (fun x h => fiber x h)
  have it := hf.integral_prod_left.restrict (s:=A)
  have low := integral_mono_ae (integrable_const (μ:=P.restrict A) lo) it (each.mono fun _ h => h.1)
  have high := integral_mono_ae it (integrable_const (μ:=P.restrict A) hi) (each.mono fun _ h => h.2)
  rw [setIntegral_const,smul_eq_mul] at low high
  constructor
  · rw [←div_eq_inv_mul,le_div_iff₀ known]; simpa only [mul_comm] using low
  · rw [←div_eq_inv_mul,div_le_iff₀ known]; simpa only [mul_comm] using high

end GTAll.Quenched
