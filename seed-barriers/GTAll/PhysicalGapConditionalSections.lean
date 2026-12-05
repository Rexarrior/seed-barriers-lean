import GTAll.PhysicalSingleClockQuadratic
import Mathlib.MeasureTheory.Integral.Prod
namespace GTAll.Clocks
open scoped NNReal
open MeasureTheory Set

/-- Integrating a single coordinate of the independent tape at its random
entry time. The set may depend arbitrarily on all frozen coordinates and on
the exact observed gap below the age, but cannot distinguish surviving gaps.
The integrability hypotheses are joint ones needed for Bochner Fubini. -/
theorem physical_gap_section_expectation {Y : Type*} [MeasurableSpace Y]
    (P : Measure Y) [SFinite P] (m : ℕ) (s t : Y → ℝ≥0) (st : ∀ y,s y≤t y)
    (Z : Y → ℝ≥0 → ℝ → ℝ)
    (mart : ∀ y,Martingale (Z y) survivingClockFiltration (gapLaw m))
    (E : Set (Y × ℝ)) (me : MeasurableSet E)
    (surv : ∀ y,∀ x>(s y:ℝ),∀ z>(s y:ℝ),(y,x)∈E ↔ (y,z)∈E)
    (is₁ : Integrable (fun p : Y × ℝ => Z p.1 (s p.1) p.2) (P.prod (gapLaw m)))
    (is₂ : Integrable (fun p : Y × ℝ => Z p.1 (t p.1) p.2) (P.prod (gapLaw m))) :
    (∫ p in E,Z p.1 (s p.1) p.2 ∂P.prod (gapLaw m))=
      ∫ p in E,Z p.1 (t p.1) p.2 ∂P.prod (gapLaw m) := by
  rw [←integral_indicator me,←integral_indicator me,integral_prod _ (is₁.indicator me),
    integral_prod _ (is₂.indicator me)]
  apply integral_congr_ae
  filter_upwards with y
  let B := Prod.mk y ⁻¹' E
  have mb : MeasurableSet B := me.preimage measurable_prodMk_left
  have past : MeasurableSet[survivingClockFiltration (s y)] B := ⟨mb,surv y⟩
  have restrict (u : Y → ℝ≥0) :
      (∫ x,E.indicator (fun p => Z p.1 (u p.1) p.2) (y,x) ∂gapLaw m)=
        ∫ x in B,Z y (u y) x ∂gapLaw m := by
    rw [←integral_indicator mb]
    congr 1
  exact (restrict s).trans (((mart y).setIntegral_eq (st y) past).trans (restrict t).symm)
end GTAll.Clocks
