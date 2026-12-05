import GTAll.PathGrid
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Variance
import Mathlib.MeasureTheory.Integral.Prod

namespace GTAll.Path

open MeasureTheory ProbabilityTheory
open scoped Classical
variable {Ω E ι : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [Fintype ι]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]

def exchange (b : Bool) {E : Type*} (x : E × E) := if b then x else x.swap

theorem copy_law (X : ι → Ω → E) (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ) :
    MeasurePreserving (fun a : Ω × Ω => fun i => (X i a.1,X i a.2))
      (μ.prod μ) (Measure.pi (fun i => (μ.map (X i)).prod (μ.map (X i)))) := by
  let ν (i : ι) := μ.map (X i)
  haveI (i : ι) : IsProbabilityMeasure (ν i) := isProbabilityMeasure_map (hm i).aemeasurable
  have hj : MeasurePreserving (fun a i => X i a) μ (Measure.pi ν) :=
    ⟨measurable_pi_iff.mpr hm,(iIndepFun_iff_map_fun_eq_pi_map (fun i => (hm i).aemeasurable)).mp hi⟩
  exact ((measurePreserving_arrowProdEquivProdArrow E E ι ν ν).symm).comp (hj.prod hj)

theorem integral_push {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {m : Measure A} {n : Measure B}
      {f : A → B} (hp : MeasurePreserving f m n) (g : B → ℝ) (hg : Measurable g) :
      (∫ x,g (f x) ∂m)=∫ y,g y ∂n := by
  rw [← hp.map_eq,integral_map hp.measurable.aemeasurable hg.aestronglyMeasurable]

theorem copy_exchange (X : ι → Ω → E) (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (b : Signs ι) (H : (ι → E × E) → ℝ) (hH : Measurable H) :
    (∫ a : Ω × Ω, H (fun i => exchange (b i) (X i a.1,X i a.2)) ∂μ.prod μ) =
    ∫ a : Ω × Ω, H (fun i => (X i a.1,X i a.2)) ∂μ.prod μ := by
  let ν (i : ι) := μ.map (X i)
  haveI (i : ι) : IsProbabilityMeasure (ν i) := isProbabilityMeasure_map (hm i).aemeasurable
  let ρ (i : ι) := (ν i).prod (ν i)
  have h (i : ι) : MeasurePreserving (exchange (b i)) (ρ i) (ρ i) := by
    cases eq : b i
    · exact Measure.measurePreserving_swap
    · exact MeasurePreserving.id _
  have hf := copy_law X hm hi
  have hs := (measurePreserving_pi ρ ρ h).comp hf
  exact (integral_push hs H hH).trans (integral_push hf H hH).symm

theorem square_integral (X : Ω → ℝ) (hx : MemLp X 2 μ) :
    (∫ x,X x ∂μ)^2 ≤ ∫ x,(X x)^2 ∂μ := by
  have h := variance_nonneg X μ
  rw [variance_def' hx] at h
  exact sub_nonneg.mp h

end GTAll.Path
