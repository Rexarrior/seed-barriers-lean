import GTAll.ClockMean

namespace GTAll.Clocks

open Finset MeasureTheory GTAll.Marks

/-- Joint pushforward, including independent thresholds on the original row space.
    Its factorisation is the independence assertion for all deterministic-time counts. -/
theorem joint_count_distribution {V : Type*} [Fintype V] (d : V → ℕ) (u : ℝ)
    (ν : V → Measure ℕ) [∀ i,IsProbabilityMeasure (ν i)] :
    (Measure.pi (fun i => clockRowLaw (d i) (ν i))).map
      (fun (w : ∀ i,(Fin (d i) → ℝ) × ℕ) i => ringCount u (w i).1)=
      Measure.pi (fun i => binomLaw (Fin (d i)) (lifetime.map (expired u))) := by
  let m := lifetime.map (expired u)
  haveI : IsProbabilityMeasure m := isProbabilityMeasure_map (expired_measurable u).aemeasurable
  haveI (i : V) : IsProbabilityMeasure (binomLaw (Fin (d i)) m) := by
    unfold binomLaw; exact isProbabilityMeasure_map (measurable_of_countable _).aemeasurable
  apply (measurePreserving_pi _ _ (f:=fun i (v : (Fin (d i) → ℝ) × ℕ) => ringCount u v.1) _).map_eq
  intro i
  refine ⟨(measurable_ring _ u).comp measurable_fst,?_⟩
  change Measure.map ((ringCount (j:=d i) u) ∘ Prod.fst) (clockRowLaw (d i) (ν i))=_
  rw [←Measure.map_map (measurable_ring _ _) measurable_fst,
    clockRowLaw,Measure.map_fst_prod,measure_univ,one_smul,count_distribution]

end GTAll.Clocks
