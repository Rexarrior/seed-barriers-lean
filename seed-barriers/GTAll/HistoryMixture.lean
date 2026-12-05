import GTAll.HistoryDistance
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Uniform

namespace GTAll.Enumeration
open Finset MeasureTheory
open scoped Classical
set_option autoImplicit false

private theorem splitSlice {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure X) [IsProbabilityMeasure ν] (T : Set (Ω × X)) (ht : MeasurableSet T) :
      (μ.prod ν).real T=∫ s,ν.real {x | (s,x)∈T} ∂μ := by
    rw [←integral_indicator_one ht]
    apply (integral_prod (T.indicator (1 : Ω × X → ℝ)) ((integrable_const (μ:=μ.prod ν) (1:ℝ)).indicator ht)).trans
    apply integral_congr_ae; apply Filter.Eventually.of_forall; intro ω
    have set := ht.preimage (measurable_const.prodMk measurable_id : Measurable (fun x : X => (ω,x)))
    exact integral_indicator_one set

private theorem boundedSlice {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure X) [IsProbabilityMeasure ν] (T : Set (Ω × X)) (ht : MeasurableSet T) :
      Integrable (fun ω => ν.real {x | (ω,x)∈T}) μ := by
    have H := (integrable_const (μ:=μ.prod ν) (1:ℝ)).indicator ht
    apply H.integral_prod_left.congr
    apply Filter.Eventually.of_forall; intro ω
    exact integral_indicator_one (ht.preimage (measurable_const.prodMk measurable_id : Measurable (fun x : X => (ω,x))))

/-- A uniform-over-external-data history bound survives adding that data to
    the observed transcript, including a continuous array of waiting times. -/
theorem mix_history_bounds {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (P : Measure A) [IsProbabilityMeasure P] (Q : Measure B) [IsProbabilityMeasure Q]
    (U : Set (Ω × A)) (V : Set (Ω × B)) (hu : MeasurableSet U) (hv : MeasurableSet V) {r : ℝ}
    (distance : ∀ ω,|P.real {x | (ω,x)∈U}-Q.real {y | (ω,y)∈V}|≤r) :
    |(μ.prod P).real U-(μ.prod Q).real V|≤r := by
  rw [splitSlice μ P U hu,splitSlice μ Q V hv,←integral_sub (boundedSlice μ P U hu) (boundedSlice μ Q V hv)]
  calc
    _ ≤ ∫ ω,|P.real {x | (ω,x)∈U}-Q.real {y | (ω,y)∈V}| ∂μ := by simpa [Real.norm_eq_abs] using
      (norm_integral_le_integral_norm (fun ω => P.real {x | (ω,x)∈U}-Q.real {y | (ω,y)∈V}))
    _ ≤ ∫ _ : Ω,r ∂μ := integral_mono ((boundedSlice μ P U hu).sub (boundedSlice μ Q V hv)).abs (integrable_const r) distance
    _ = r := by simp

/-- For a uniform finite fibre the mean of the indicator is its actual
    probability, directly including conditioning on the simple subset. -/
theorem finite_uniform_test {X : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X]
    (H : Finset X) (hp : H.Nonempty) (A : Set X) :
    (PMF.uniformOfFinset H hp).toMeasure.real A=conditionalAverage H (fun f => if f∈A then 1 else 0) := by
  classical
  rw [measureReal_def,PMF.toMeasure_uniformOfFinset_apply _ _ MeasurableSet.of_discrete,ENNReal.toReal_div]
  unfold conditionalAverage
  simp only [ENNReal.toReal_natCast]
  rw [←sum_filter]
  simp

end GTAll.Enumeration
