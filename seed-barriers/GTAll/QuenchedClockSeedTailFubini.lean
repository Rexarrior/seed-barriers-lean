import GTAll.QuenchedOriginalTrialEventDisintegration
import GTAll.QuenchedSeedFillerExchange
import GTAll.QuenchedExactPrivateSeeds
namespace GTAll.Service
open Set MeasureTheory Filter GTAll.Revealment GTAll.Quenched GTAll.Clocks GTAll.Marks
open Classical

/-- Exchange numerical clocks with a finite seed/tape event at an observation.
The probability remains that of a joint event on one seed and one tape. -/
theorem clock_seed_tape_event_fubini {S B Ω : Type*} [Fintype S] [Fintype B] [MeasurableSpace S]
    [MeasurableSingletonClass S] [MeasurableSpace B] [MeasurableSingletonClass B] [MeasurableSpace Ω]
    (σ : Measure S) [IsProbabilityMeasure σ] (P : Measure B) [IsProbabilityMeasure P] (η : Measure Ω) [IsProbabilityMeasure η]
    (A : S → B → Ω → Prop) (am : ∀ s b,MeasurableSet {ω | A s b ω}) :
    Measurable (fun ω => (σ.prod P).real {y | A y.1 y.2 ω}) ∧
      (∫ ω,(σ.prod P).real {y | A y.1 y.2 ω} ∂η)=∫ s,(P.prod η).real {y | A s y.1 y.2} ∂σ := by
  let tag s b (ω : Ω) : ℝ := if A s b ω then 1 else 0
  have tm s b : Measurable (tag s b) := Measurable.ite (am s b) measurable_const measurable_const
  let G (y : (S×B) × Ω) := tag y.1.1 y.1.2 y.2
  have gm : Measurable G := (measurable_from_prod_countable (f:=fun z : Ω × (S×B) => G (z.2,z.1)) (fun p => tm p.1 p.2)).comp measurable_swap
  have gi : Integrable G ((σ.prod P).prod η) := (integrable_const (1:ℝ)).mono' gm.aestronglyMeasurable (.of_forall (fun z => by dsimp only [G,tag]; split_ifs <;> norm_num))
  have eq ω : (∫ y : S×B,G (y,ω) ∂σ.prod P)=(σ.prod P).real {y | A y.1 y.2 ω} :=
    integral_indicator_one (Set.to_countable _).measurableSet
  constructor
  · simp_rw [←eq]
    exact gm.stronglyMeasurable.integral_prod_left'.measurable
  · simp_rw [←eq]
    rw [←integral_prod_symm _ gi,integral_prod _ gi,integral_prod _ gi.integral_prod_left]
    apply integral_congr_ae
    refine .of_forall (fun s => ?_)
    let Y (y : B×Ω) := tag s y.1 y.2
    have ym : Measurable Y := (measurable_from_prod_countable (f:=fun z : Ω × B => Y (z.2,z.1)) (tm s)).comp measurable_swap
    have yi : Integrable Y (P.prod η) := (integrable_const (1:ℝ)).mono' ym.aestronglyMeasurable (.of_forall (fun z => by dsimp only [Y,tag]; split_ifs <;> norm_num))
    have ma : MeasurableSet {y : B×Ω | A s y.1 y.2} := by
      have eq : {y : B×Ω | A s y.1 y.2}=Y ⁻¹' {1} := by
        ext y; simp only [Y,tag,Set.mem_preimage,mem_singleton_iff,mem_setOf_eq]; split_ifs <;> simp_all only [zero_ne_one,eq_self]
      exact eq ▸ ym (measurableSet_singleton 1)
    exact (integral_prod _ yi).symm.trans (integral_indicator_one ma)

/-- An original seed/graph event can be priced on a padded tape without
changing its probability, independently of all other tests on that same tape. -/
theorem exact_seed_filler_event {S I U : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
    [Fintype I] [Fintype U] (σ : Measure S) [IsProbabilityMeasure σ] (μ : Measure Bool) [IsProbabilityMeasure μ]
    (A : Set (S × Bits I)) :
    let P := Measure.pi (fun _ : I⊕U => μ)
    let Q := Measure.pi (fun _ : I => μ)
    (σ.prod P).real {y | (y.1,fun i => y.2 (.inl i))∈A}=(σ.prod Q).real A := by
  intro P Q
  let read (x : Bits (I⊕U)) (i : I) := x (.inl i)
  let join := MeasurableEquiv.sumPiEquivProdPi (fun _ : I⊕U => Bool)
  have mr : Measurable read := measurable_pi_lambda _ (fun i => measurable_pi_apply (Sum.inl (β:=U) i))
  have mp : P.map read=Q := by
    change P.map (Prod.fst ∘ join)=Q
    rw [←Measure.map_map measurable_fst join.measurable,(measurePreserving_sumPiEquivProdPi (fun _ : I⊕U => μ)).map_eq]
    simp only [Measure.map_fst_prod,measure_univ,one_smul,Q]
  have keep : (σ.prod P).map (Prod.map id read)=σ.prod Q := by
    rw [←Measure.map_prod_map σ P measurable_id mr,Measure.map_id,mp]
  rw [←keep,map_measureReal_apply (measurable_id.prodMap mr) (Set.to_countable A).measurableSet]
  rfl
end GTAll.Service
