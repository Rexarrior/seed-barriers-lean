import GTAll.DeadlinePhysicalRows
import GTAll.QueueExactRankCap

namespace GTAll.Quenched
open MeasureTheory

/-- If the conditional completed array at every fixed seed set has its
prescribed product law, integrating the original edges and fillers with the
exact seed law gives precisely the product of seeds and the completed array. -/
theorem original_seed_word_product {S X Y : Type*} [Fintype S] [Fintype X] [Fintype Y]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    (μ : Measure S) (P : Measure X) (Q : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (F : S → X → Y) (law : ∀ s,P.map (F s)=Q) :
    (μ.prod P).map (fun z : S × X => (z.1,F z.1 z.2))=μ.prod Q := by
  ext A ma
  rw [Measure.map_apply (measurable_of_countable _) ma,Measure.prod_apply MeasurableSet.of_discrete,Measure.prod_apply ma]
  apply lintegral_congr
  intro s
  change P ((F s) ⁻¹' ((Prod.mk s) ⁻¹' A))=Q ((Prod.mk s) ⁻¹' A)
  rw [←Measure.map_apply (measurable_of_countable _) (measurable_prodMk_left ma),law]

end GTAll.Quenched
