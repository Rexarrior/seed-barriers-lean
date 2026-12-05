import GTAll.AnnealedNormalizedCounts
import GTAll.ERRandomSeeds

namespace GTAll.ERCenter
open GTAll.Marks GTAll.Rows Finset MeasureTheory

/-- The law whose characteristic function and second moment are used in
the annealed proof is the push-forward of the genuine random-seed graph
experiment. The seed law may be any independent exact-cardinality law. -/
theorem random_seed_normalized_law {n : ℕ} (t a : ℕ) (w : ℝ)
    [MeasurableSpace (Finset (Fin n))] [DiscreteMeasurableSpace (Finset (Fin n))]
    (θ : Measure (Finset (Fin n))) [IsProbabilityMeasure θ] (card : ∀ᵐ S ∂θ,S.card=a)
    (ν : Measure ℕ) (μ : Measure Bool) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] :
    let P := ((Measure.pi (fun _ : Fin n => ν)).prod (innovationLaw n (Fin n) μ)).prod θ
    let m := n-a
    let Q := bin (μ.real {true}) t (thresholdCDF ν)
    let X (z : ((Fin n → ℕ) × Innovations n (Fin n)) × Finset (Fin n)) :=
      lastingCount z.2 z.1.1 (fullTape z.2 z.1.1 z.1.2) t
    let norm (k : ℕ) := ((k:ℝ)-m*Q)/w
    let D := (binomLaw (Fin m) (hitLaw t t ν μ)).map norm
    P.map (fun z => norm (X z))=D ∧ Integrable (fun y : ℝ => y^2) D ∧
      (∫ y : ℝ,y^2 ∂D)=m*Q*(1-Q)/w^2 := by
  intro P m Q X norm D
  obtain ⟨mx,h⟩ := random_seed_count n t a θ card ν μ
  have hm : Measurable norm := measurable_of_countable _
  have law : P.map X=binomLaw (Fin m) (hitLaw t t ν μ) := h.trans (congrArg (fun j : ℕ => binomLaw (Fin j) (hitLaw t t ν μ))
    (show Fintype.card (Fin n)-a=m by simp [m]))
  haveI : IsProbabilityMeasure (hitLaw t t ν μ) := isProbabilityMeasure_map (measurable_of_countable _).aemeasurable
  have moment := true_count_square_law (Fin m) (hitLaw t t ν μ) w
  refine ⟨?_,?_⟩
  · change P.map (norm ∘ X)=_
    rw [←Measure.map_map hm mx,law]
  · simpa only [Fintype.card_fin,threshold_crossing_real] using moment

end GTAll.ERCenter
