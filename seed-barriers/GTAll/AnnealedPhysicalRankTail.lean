import GTAll.AnnealedCenterCDF

namespace GTAll.ERCenter
open MeasureTheory GTAll.Rows GTAll.Marks GTAll.HitTimes

theorem original_centered_tail {n : ℕ} (S : Finset (Fin n)) (r : ℕ) (w y : ℝ)
    (ν : Measure ℕ) (μ : Measure Bool) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] :
    let P := (Measure.pi (fun _ : Fin n => ν)).prod (innovationLaw n (Fin n) μ)
    P.real {z | -y≤centeredCount S ν μ r z/w}=
      (normalizedRankProbability S r w ν μ : Measure ℝ).real (Set.Ici (-y)) := by
  intro P
  let m := Fintype.card {v : Fin n // v∉S}
  let q := bin (μ.real {true}) r (thresholdCDF ν)
  let f (j : ℕ) := ((j:ℝ)-m*q)/w
  let X (z : (Fin n → ℕ) × Innovations n (Fin n)) := lastingCount S z.1 (fullTape S z.1 z.2) r
  have eq : P.map X=binomLaw {v : Fin n // v∉S} (hitLaw r r ν μ) := full_count_law S ν μ r
  have xm : Measurable X := by
    let h := fun z : (Fin n → ℕ) × Innovations n (Fin n) => (z.1,prefixTape r (fullTape S z.1 z.2))
    have hm : Measurable h := measurable_fst.prodMk ((prefix_measurable r).comp (fullTape_measurable S))
    exact (measurable_of_countable (fun z => nonseedCount S z.1 z.2 r)).comp hm
  have fm : Measurable f := measurable_of_countable _
  have hit : erParameter ν μ r=q := by
    dsimp only [q]; rw [←threshold_crossing_real]
    exact congrArg ENNReal.toReal (threshold_binomial_parameter r ν μ).symm
  change _=((binomLaw {v : Fin n // v∉S} (hitLaw r r ν μ)).map f).real _
  rw [←eq,map_measureReal_apply fm measurableSet_Ici,map_measureReal_apply xm (fm measurableSet_Ici)]
  congr 1
  ext z
  change (-y≤((X z:ℝ)-m*erParameter ν μ r)/w) ↔ -y≤((X z:ℝ)-m*q)/w
  rw [hit]

end GTAll.ERCenter
