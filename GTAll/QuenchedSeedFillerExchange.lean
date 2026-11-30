import GTAll.QuenchedSeedTapeEventTransfer
namespace GTAll.Quenched
open MeasureTheory GTAll.Revealment

/-- Averaging the seed and the complete physical tape in the true phase
equals averaging the same shared free-edge cube outside the seed average.
Arbitrary dependence of the phase on the seed and the graph is allowed. -/
theorem finite_phase_seed_filler_exchange {S I U : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
    [Fintype I] [Fintype U] (σ : Measure S) [IsProbabilityMeasure σ] (μ : Measure Bool) [IsProbabilityMeasure μ]
    (F : S → Bits I → ℂ) :
    let P := Measure.pi (fun _ : I⊕U => μ)
    let Q := Measure.pi (fun _ : I => μ)
    (∫ s,∫ x,F s (fun i => x (.inl i)) ∂P ∂σ)=∫ b,∫ s,F s b ∂σ ∂Q := by
  intro P Q
  let π (x : Bits (I⊕U)) (i : I) := x (.inl i)
  let join := MeasurableEquiv.sumPiEquivProdPi (fun _ : I⊕U => Bool)
  have mp : Measurable π := measurable_pi_lambda _ (fun i => measurable_pi_apply (Sum.inl (β:=U) i))
  have keep : P.map π=Q := by
    change P.map (Prod.fst ∘ join)=Q
    rw [←Measure.map_map measurable_fst join.measurable,(measurePreserving_sumPiEquivProdPi (fun _ : I⊕U => μ)).map_eq]
    simp only [Measure.map_fst_prod,measure_univ,one_smul,Q]
  have marginal s : (∫ x,F s (π x) ∂P)=∫ b,F s b ∂Q := by
    rw [←keep,integral_map mp.aemeasurable (measurable_of_countable _).aestronglyMeasurable]
  change (∫ s,∫ x,F s (π x) ∂P ∂σ)=_
  simp_rw [marginal]
  exact integral_integral_swap (μ:=σ) (ν:=Q) (f:=F) Integrable.of_finite
end GTAll.Quenched
