import GTAll.PhysicalGapConditionalSections
import GTAll.PhysicalIndependentGapCoordinates
namespace GTAll.Clocks
open MeasureTheory Set

/-- Leave one actual interarrival coordinate unintegrated, in either direction:
all other clocks have their original independent laws. -/
noncomputable def isolatedGap {k : ℕ} (i : Fin (k+1)) :
    (Fin (k+1) → ℝ) ≃ᵐ ((Fin k → ℝ) × ℝ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ) i).trans MeasurableEquiv.prodComm

theorem isolated_gap_law {k : ℕ} (i : Fin (k+1)) :
    MeasurePreserving (isolatedGap i) (Measure.pi (fun a : Fin (k+1) => gapLaw (otherPartners a)))
      ((Measure.pi (fun a : Fin k => gapLaw (otherPartners (i.succAbove a)))).prod (gapLaw (otherPartners i))) :=
  Measure.measurePreserving_swap.comp (measurePreserving_piFinSuccAbove (fun a => gapLaw (otherPartners a)) i)

/-- Single-rank martingale balance expressed on the whole finite vector, not
on an auxiliary iid copy. All other original waiting times are frozen. -/
theorem independent_coordinate_past_test {k : ℕ} (i : Fin (k+1))
    (s t : (Fin k → ℝ) → NNReal) (st : ∀ y,s y≤t y)
    (Z : (Fin k → ℝ) → NNReal → ℝ → ℝ)
    (mart : ∀ y,Martingale (Z y) survivingClockFiltration (gapLaw (otherPartners i)))
    (E : Set (Fin (k+1) → ℝ)) (me : MeasurableSet E)
    (surv : ∀ y,∀ x>(s y:ℝ),∀ z>(s y:ℝ),(isolatedGap i).symm (y,x)∈E ↔ (isolatedGap i).symm (y,z)∈E)
    (int : ∀ u∈({s,t}:Set ((Fin k → ℝ) → NNReal)),
      Integrable (fun w => let p := isolatedGap i w; Z p.1 (u p.1) p.2)
        (Measure.pi (fun a : Fin (k+1) => gapLaw (otherPartners a)))) :
    let Q := Measure.pi (fun a : Fin (k+1) => gapLaw (otherPartners a))
    (∫ w in E,let p := isolatedGap i w; Z p.1 (s p.1) p.2 ∂Q)=
      ∫ w in E,let p := isolatedGap i w; Z p.1 (t p.1) p.2 ∂Q := by
  let e := isolatedGap i
  let μ := Measure.pi (fun a : Fin k => gapLaw (otherPartners (i.succAbove a)))
  let q := gapLaw (otherPartners i)
  let Q := Measure.pi (fun a : Fin (k+1) => gapLaw (otherPartners a))
  let B := e.symm ⁻¹' E
  have law : MeasurePreserving e Q (μ.prod q) := isolated_gap_law i
  have sm : MeasurableSet B := e.symm.measurable me
  have hi (u) (mem : u∈({s,t}:Set ((Fin k → ℝ) → NNReal))) :
      Integrable (fun p : (Fin k → ℝ) × ℝ => Z p.1 (u p.1) p.2) (μ.prod q) :=
    (law.integrable_comp_emb e.measurableEmbedding).1 (int u mem)
  have test := physical_gap_section_expectation μ (otherPartners i) s t st Z mart B sm surv
    (hi s (by simp)) (hi t (by simp))
  have step (u : (Fin k → ℝ) → NNReal) :
      (∫ w in E, Z (e w).1 (u (e w).1) (e w).2 ∂Q)=
        ∫ p in B,Z p.1 (u p.1) p.2 ∂μ.prod q := by
    have pre : e ⁻¹' B=E := by ext x; simp [B]
    rw [←law.setIntegral_preimage_emb e.measurableEmbedding,pre]
  exact (step s).trans (test.trans (step t).symm)
end GTAll.Clocks
