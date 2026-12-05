import GTAll.ReferenceAverageOrder
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

namespace GTAll.Quenched
open MeasureTheory ProbabilityTheory Filter Topology
open scoped BoundedContinuousFunction

/-- The conditional probability measure after averaging the independent
seed order, at a fixed environment. -/
noncomputable def orderMixture {O : Type*} [Countable O] [MeasurableSpace O] [MeasurableSingletonClass O]
    (U : Measure O) [IsProbabilityMeasure U] (μ : O → ProbabilityMeasure ℝ) : ProbabilityMeasure ℝ :=
  let κ : Kernel O ℝ := ⟨fun π => (μ π : Measure ℝ),measurable_of_countable _⟩
  letI : IsMarkovKernel κ := ⟨fun π => (μ π).prop⟩
  ⟨κ ∘ₘ U,inferInstance⟩

/-- Integration of any bounded continuous test against the actual
order mixture is the iterated conditional expectation. -/
theorem order_mixture_test {O : Type*} [Countable O] [MeasurableSpace O] [MeasurableSingletonClass O]
    (U : Measure O) [IsProbabilityMeasure U] (μ : O → ProbabilityMeasure ℝ) (f : ℝ →ᵇ ℝ) :
    (∫ z,f z ∂(orderMixture U μ : Measure ℝ))=∫ π,∫ z,f z ∂(μ π : Measure ℝ) ∂U := by
  let κ : Kernel O ℝ := ⟨fun π => (μ π : Measure ℝ),measurable_of_countable _⟩
  letI : IsMarkovKernel κ := ⟨fun π => (μ π).prop⟩
  have int : Integrable (fun z => f z) (κ ∘ₘ U) := (integrable_const ‖f‖).mono'
    f.continuous.measurable.aestronglyMeasurable (.of_forall f.norm_coe_le_norm)
  change (∫ z,f z ∂(κ ∘ₘ U))=_
  rw [Measure.comp_eq_comp_const_apply] at int ⊢
  exact Kernel.integral_comp int

/-- Weak convergence of the random conditional probability measures
survives averaging over an independent finite or countable order. Both
convergences are in probability on the indicated changing spaces.
There is no uniform-in-order assumption. -/
theorem order_mixture_weak_limit {E O : ℕ → Type*} [∀ n,Countable (E n)] [∀ n,Countable (O n)]
    [∀ n,MeasurableSpace (E n)] [∀ n,MeasurableSingletonClass (E n)]
    [∀ n,MeasurableSpace (O n)] [∀ n,MeasurableSingletonClass (O n)]
    (P : ∀ n,Measure (E n)) (U : ∀ n,Measure (O n)) [∀ n,IsProbabilityMeasure (P n)] [∀ n,IsProbabilityMeasure (U n)]
    (μ : ∀ n,E n → O n → ProbabilityMeasure ℝ) (ν : ProbabilityMeasure ℝ)
    (lim : Tendsto (fun i : (n : ℕ) × (E n × O n) => μ i.1 i.2.1 i.2.2)
      (environmentFilter (fun n => (P n).prod (U n))) (𝓝 ν)) :
    Tendsto (fun i : (n : ℕ) × E n => orderMixture (U i.1) (μ i.1 i.2)) (environmentFilter P) (𝓝 ν) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  let F (n : ℕ) (z : E n × O n) := ∫ x,f x ∂(μ n z.1 z.2 : Measure ℝ)
  let y := ∫ x,f x ∂(ν : Measure ℝ)
  have cap (n : ℕ) (z : E n × O n) : |F n z-y|≤‖f‖+|y| := by
    have b := norm_integral_le_of_norm_le_const (μ:=(μ n z.1 z.2 : Measure ℝ))
      (f:=fun x => f x) (.of_forall f.norm_coe_le_norm)
    have bound : |F n z|≤‖f‖ := by simpa only [Real.norm_eq_abs,measureReal_univ_eq_one,mul_one,F] using b
    exact (abs_sub _ _).trans (add_le_add_right bound _)
  have t := conditional_average_limit P U F y (‖f‖+|y|) cap
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp lim f)
  exact t.congr (fun i => (order_mixture_test (U i.1) (μ i.1 i.2) f).symm)
end GTAll.Quenched
