import GTAll.WindowResidualCounts
import GTAll.AnnealedPhysicalRankTail

namespace GTAll.ERCenter
open MeasureTheory Finset GTAll.Rows GTAll.Marks GTAll.HitTimes Real

/-- The failure parameter is the probability of a strict binomial
shortfall for an independent copy of the threshold. -/
theorem residual_failure_parameter (t : ℕ) (ν : Measure ℕ) (μ : Measure Bool)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] :
    (hitLaw t t ν μ).real {false}=(ν.prod (binomLaw (Fin t) μ)).real {z | z.2<z.1} := by
  let b := hitLaw t t ν μ
  haveI : IsProbabilityMeasure b := isProbabilityMeasure_map (measurable_of_countable _).aemeasurable
  let D := binomLaw (Fin t) μ
  haveI : IsProbabilityMeasure D := isProbabilityMeasure_map (measurable_of_countable _).aemeasurable
  have hit := congrArg ENNReal.toReal (threshold_binomial_parameter t ν μ)
  change b.real {true}=(ν.prod D).real {z | z.1≤z.2} at hit
  change b.real {false}=(ν.prod D).real {z | z.2<z.1}
  rw [show ({false}:Set Bool)=({true}:Set Bool)ᶜ by ext x; cases x <;> simp,
    show {z : ℕ × ℕ | z.2<z.1}={z : ℕ × ℕ | z.1≤z.2}ᶜ by apply Set.ext; intro x; change x.2<x.1 ↔ ¬x.1≤x.2; omega,
    measureReal_compl MeasurableSet.of_discrete,measureReal_compl MeasurableSet.of_discrete,
    measureReal_univ_eq_one,measureReal_univ_eq_one,hit]

/-- Sharp finite residual prices at passage, integrating out all the
unobserved mark coordinates of the original graph. r is any fixed
rank no larger than the activation target. -/
theorem original_residual_prices {n : ℕ} (S : Finset (Fin n)) (r b : ℕ) (rb : r≤b)
    (ν : Measure ℕ) (μ : Measure Bool) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {e : ℝ} (ep : 0<e) :
    let m := n-S.card
    let η := (ν.prod (binomLaw (Fin r) μ)).real {z | z.2<z.1}
    let T := Measure.pi (fun _ : Fin n => ν)
    let G := Measure.pi (fun _ : Address n (Fin n) => μ)
    let size (z : (Fin n → ℕ) × (Address n (Fin n) → Bool)) := (closure (graph z.2) z.1 S).card
    (T.prod G).real {z | b≤size z ∧ (m:ℝ)*η+e<(n-size z:ℕ)}≤exp (-2*e^2/(m:ℝ)) ∧
      (T.prod G).real {z | b≤size z ∧ size z<n}≤(m:ℝ)*η := by
  intro m η T G size
  let I := {v : Fin n // v∉S}
  let law := hitLaw r r ν μ
  let P := T.prod (innovationLaw n (Fin n) μ)
  let X (z : (Fin n → ℕ) × Innovations n (Fin n)) := lastingCount S z.1 (fullTape S z.1 z.2) r
  haveI : IsProbabilityMeasure law := isProbabilityMeasure_map (measurable_of_countable _).aemeasurable
  have mx : Measurable X := by
    let h := fun z : (Fin n → ℕ) × Innovations n (Fin n) => (z.1,prefixTape r (fullTape S z.1 z.2))
    have mh : Measurable h := measurable_fst.prodMk ((prefix_measurable r).comp (fullTape_measurable S))
    exact (measurable_of_countable (fun z => nonseedCount S z.1 z.2 r)).comp mh
  have count : P.map X=binomLaw I law := full_count_law S ν μ r
  have prices := failed_binomial_prices I law ep
  have im : Fintype.card I=m := by simp [I,m,Fintype.card_subtype_compl]
  change _ ∧ _ at prices
  rw [im,show law.real {false}=η from residual_failure_parameter r ν μ,←count,
    map_measureReal_apply mx MeasurableSet.of_discrete,map_measureReal_apply mx MeasurableSet.of_discrete] at prices
  let forget := Prod.map (id : (Fin n → ℕ) → _) (Prod.fst : Innovations n (Fin n) → _)
  have proj : MeasurePreserving Prod.fst (innovationLaw n (Fin n) μ) G :=
    ⟨measurable_fst,by simp [innovationLaw,G,Measure.map_fst_prod]⟩
  have map : MeasurePreserving forget P (T.prod G) := (MeasurePreserving.id T).prod proj
  have transfer (E : Set ((Fin n → ℕ) × (Address n (Fin n) → Bool))) :
      (T.prod G).real E=P.real (forget ⁻¹' E) :=
    (congrArg ENNReal.toReal (map.measure_preimage E.to_countable.measurableSet.nullMeasurableSet)).symm
  constructor
  · rw [transfer]
    apply (measureReal_mono ?_).trans prices.1
    intro z hz
    obtain ⟨reach,large⟩ := hz
    have le := residual_at_passed_rank S z.1 z.2 r (rb.trans reach)
    exact large.trans_le (Nat.cast_le.mpr le)
  · rw [transfer]
    apply (measureReal_mono ?_).trans prices.2
    intro z hz
    obtain ⟨reach,short⟩ := hz
    have le := residual_at_passed_rank S z.1 z.2 r (rb.trans reach)
    exact Nat.sub_pos_iff_lt.mp ((Nat.sub_pos_of_lt short).trans_le le)

end GTAll.ERCenter
