import GTAll.AnnealedRandomRankLaw
import GTAll.AnnealedGaussianTail
import GTAll.AnnealedManuscriptTransform

namespace GTAll.ERCenter
open MeasureTheory Filter Topology GTAll.Rows GTAll.Marks GTAll.GaussianLimit

/-- The single physical rank is viewed as a probability measure on the reals
for applying the proved characteristic-inversion step. -/
noncomputable def normalizedRankProbability {n : ℕ} (S : Finset (Fin n)) (r : ℕ) (w : ℝ)
    (ν : Measure ℕ) (μ : Measure Bool) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] : ProbabilityMeasure ℝ :=
  let m := Fintype.card {v : Fin n // v∉S}
  let q := bin (μ.real {true}) r (thresholdCDF ν)
  let b := hitLaw r r ν μ
  letI : IsProbabilityMeasure b := isProbabilityMeasure_map (measurable_of_countable _).aemeasurable
  let D := binomLaw {v : Fin n // v∉S} b
  letI : IsProbabilityMeasure D := isProbabilityMeasure_map (measurable_of_countable _).aemeasurable
  let Z := fun j : ℕ => ((j:ℝ)-m*q)/w
  ⟨D.map Z,isProbabilityMeasure_map (measurable_of_countable Z).aemeasurable⟩

theorem physical_normalized_cf {n : ℕ} (S : Finset (Fin n)) (r : ℕ) (w ξ : ℝ)
    (ν : Measure ℕ) (μ : Measure Bool) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] :
    let m := Fintype.card {v : Fin n // v∉S}
    let q := bin (μ.real {true}) r (thresholdCDF ν)
    let P := (Measure.pi (fun _ : Fin n => ν)).prod (innovationLaw n (Fin n) μ)
    let X (z : (Fin n → ℕ) × Innovations n (Fin n)) := lastingCount S z.1 (fullTape S z.1 z.2) r
    charFun (normalizedRankProbability S r w ν μ : Measure ℝ) ξ=
      ∫ z,Complex.exp ((((X z:ℝ)-m*q)*(ξ/w):ℝ)*Complex.I) ∂P := by
  intro m q P X
  let Z (j : ℕ) := ((j:ℝ)-m*q)/w
  let b := hitLaw r r ν μ
  have xm : Measurable X := by
    let f := fun z : (Fin n → ℕ) × Innovations n (Fin n) => (z.1,prefixTape r (fullTape S z.1 z.2))
    have mf : Measurable f := measurable_fst.prodMk ((prefix_measurable r).comp (fullTape_measurable S))
    exact (measurable_of_countable (fun z => nonseedCount S z.1 z.2 r)).comp mf
  have eq : P.map X=binomLaw {v : Fin n // v∉S} b := full_count_law S ν μ r
  rw [charFun_apply_real]
  change (∫ y : ℝ,Complex.exp ((ξ:ℂ)*y*Complex.I) ∂(binomLaw {v : Fin n // v∉S} b).map Z)=_
  rw [←eq,integral_map (measurable_of_countable Z).aemeasurable (show AEStronglyMeasurable (fun y : ℝ => Complex.exp ((ξ:ℂ)*y*Complex.I)) _ from (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).aestronglyMeasurable),integral_map xm.aemeasurable (by exact
    (measurable_of_countable _).aestronglyMeasurable)]
  apply integral_congr_ae
  refine .of_forall (fun z => ?_)
  dsimp only [Z]
  push_cast
  congr 1
  ring

theorem physical_normalized_moment {n : ℕ} (S : Finset (Fin n)) (r : ℕ) (w : ℝ)
    (ν : Measure ℕ) (μ : Measure Bool) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] :
    let m := Fintype.card {v : Fin n // v∉S}
    let q := bin (μ.real {true}) r (thresholdCDF ν)
    let P := (normalizedRankProbability S r w ν μ : Measure ℝ)
    Integrable (fun y : ℝ => y^2) P ∧ (∫ y : ℝ,y^2 ∂P)=m*q*(1-q)/w^2 := by
  haveI : IsProbabilityMeasure (hitLaw r r ν μ) := isProbabilityMeasure_map (measurable_of_countable _).aemeasurable
  simpa only [threshold_crossing_real] using
    true_count_square_law {v : Fin n // v∉S} (hitLaw r r ν μ) w

end GTAll.ERCenter
