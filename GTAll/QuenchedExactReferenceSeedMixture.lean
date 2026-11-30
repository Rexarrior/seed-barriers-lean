import GTAll.QuenchedPhysicalReferenceAtCommonRank
import GTAll.ReferenceOrderWeakLaw
import GTAll.QuenchedObservedClosureLaw
namespace GTAll.Quenched
open Set MeasureTheory ProbabilityTheory GTAll.Marks GTAll.ERCenter GTAll.SeedCoupling GTAll.Service GTAll.Clocks GTAll.Revealment
open Classical
set_option maxHeartbeats 1000000
attribute [local instance 2000] wordProbabilityEq

theorem order_mixture_event_mass {O : Type*} [Countable O] [MeasurableSpace O] [MeasurableSingletonClass O]
    (U : Measure O) [IsProbabilityMeasure U] (law : O → ProbabilityMeasure ℝ) (A : Set ℝ) (am : MeasurableSet A) :
    (orderMixture U law : Measure ℝ).real A=∫ π,(law π : Measure ℝ).real A ∂U := by
  let K : Kernel O ℝ := ⟨fun π => (law π : Measure ℝ),measurable_of_countable _⟩
  letI : IsMarkovKernel K := ⟨fun π => (law π).prop⟩
  let one := A.indicator (fun _ => (1:ℝ))
  have int : Integrable one (K ∘ₘ U) := (integrable_const _).indicator am
  have step : (∫ x,one x ∂K ∘ₘ U)=∫ π,∫ x,one x ∂K π ∂U := by
    rw [Measure.comp_eq_comp_const_apply] at int ⊢
    exact Kernel.integral_comp int
  rw [←integral_indicator_one am]
  exact step.trans (integral_congr_ae (.of_forall fun π => integral_indicator_one am))

private theorem seed_product_event_mixture {O S X : Type*}
    [Countable O] [MeasurableSpace O] [MeasurableSingletonClass O]
    [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]
    [Countable X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (U : Measure O) (σ : Measure S) (P : Measure X) [IsProbabilityMeasure U]
    [IsProbabilityMeasure σ] [IsProbabilityMeasure P] (seed : O → S) (value : S → X → ℝ)
    (law : O → ProbabilityMeasure ℝ) (A : Set ℝ) (ma : MeasurableSet A) (push : U.map seed=σ)
    (price : ∀ o,P.real (value (seed o) ⁻¹' A)=(law o : Measure ℝ).real A) :
    (σ.prod P).real {z | value z.1 z.2∈A}=(orderMixture U law : Measure ℝ).real A := by
  rw [independent_section_probability,order_mixture_event_mass U law A ma,←push,
    integral_map (measurable_of_countable seed).aemeasurable (measurable_of_countable _).aestronglyMeasurable]
  exact integral_congr_ae (.of_forall price)

attribute [local irreducible] earlyGraphWord expectedMass ordinaryMass seeds PMF.uniformOfFintype imageSet orderMixture wordReferenceLaw

/-- For every Borel test, the seed-average on the original full tape
equals the order-mixture measure evaluated by the Gaussian reference
theorem. The two horizons need only contain the common empirical rank. -/
theorem frozen_seed_reference_equals_order_mixture {n : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [DiscreteMeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableSpace (Finset (Fin n))] [DiscreteMeasurableSpace (Finset (Fin n))]
    (r : Fin n → ℕ) (H : SimpleGraph (Ordinary r)) [DecidableEq H.ConnectedComponent] (k : Fin (n+1))
    (delay : Finset (Fin n) → Fin n → ℝ) (ord scan : Equiv.Perm (Fin n))
    (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n)) (f h g : ℕ) (hf : h≤f) (hg : h≤g)
    {p : ℝ} (hp : 0<p) (p1 : p<1) (α : ℝ) (A : Set ℝ) (ma : MeasurableSet A) :
    let D := randomEdges (Finset.univ.filter (fun v => 2≤r v))
    let I := PhysicalCell (Fin n) f (Fintype.card (Fin n))
    let P := Measure.pi (fun _ : ↥D ⊕ I => coin p p1.le)
    let M (S : Finset (Fin n)) := graphModel r H S (delay S) (labelOrder scan) (graphWalk r H walk) n (n+1) none
    let seen S := (initial (graphInitial r H S (labelOrder ord)) (∅ : Finset H.ConnectedComponent)).seen
    let value S x := α*((ordinaryMass (fun u => (members (M S) u).card) (seen S) f
      (wordColumns (M S) (earlyGraphWord r H S (delay S) ord scan walk f x)) h:ℝ)-expectedMass (M S) (seen S) p h)
    let σ := seeds (V:=Fin n) k.val (by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ k.isLt)
    let U := (PMF.uniformOfFintype (Equiv.Perm (Fin n))).toMeasure
    let seed (π : Equiv.Perm (Fin n)) := imageSet (prefixTemplate k) π
    let law (π : Equiv.Perm (Fin n)) := wordReferenceLaw r H (seed π) (delay (seed π)) ord scan walk g h p p1.le α
    (σ.prod P).real {z | value z.1 z.2∈A}=(orderMixture U law : Measure ℝ).real A := by
  intro D I P M seen value σ U seed law
  have fixed (S : Finset (Fin n)) : P.real (value S ⁻¹' A)=(wordReferenceLaw r H S (delay S) ord scan walk g h p p1.le α : Measure ℝ).real A :=
    original_reference_value_law_across_horizons r H S (delay S) (delay S) ord scan ord scan walk walk f h g hf hg hp p1 α A ma
  have push : U.map seed=σ := by
    simpa only [U,seed,σ,prefix_template_card] using uniform_image (prefixTemplate k)
  exact seed_product_event_mixture U σ P seed value law A ma push (fun π => fixed (seed π))
end GTAll.Quenched
