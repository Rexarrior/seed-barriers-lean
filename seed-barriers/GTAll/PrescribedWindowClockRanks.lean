import GTAll.ReferenceWeightedFactors
import GTAll.ClockCounts

namespace GTAll.Clocks
open MeasureTheory GTAll.Marks GTAll.ERCenter GTAll.GaussianLimit Finset

/-- Event defining the leading clock indicator in the prescribed Gaussian
and Brownian windows. Thresholds can have arbitrary positive support. -/
noncomputable def firstOrdinaryHit (j : ℕ) (u : ℝ) (w : (Fin j → ℝ) × ℕ) : Bool :=
  decide (w.2=1 ∧ 0<ringCount u w.1)

theorem first_ordinary_hit_measurable (j : ℕ) (u : ℝ) : Measurable (firstOrdinaryHit j u) := by
  apply measurable_to_bool
  rw [show (firstOrdinaryHit j u) ⁻¹' {true}=Prod.snd ⁻¹' ({1}:Set ℕ) ∩
    Prod.fst ⁻¹' (ringCount u ⁻¹' Set.Ioi (0:ℕ)) by ext w; simp [firstOrdinaryHit]]
  exact (measurable_snd (measurableSet_singleton 1)).inter (measurable_fst (measurable_ring j u measurableSet_Ioi))

theorem first_ordinary_hit_mass (j : ℕ) {u : ℝ} (hu : 0≤u) (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    ((clockRowLaw j ν).map (firstOrdinaryHit j u)).real {true} =
      ν.real {1}*(1-(1-hitProb u)^j) := by
  let m := lifetime.map (expired u)
  let P := Measure.pi (fun _ : Fin j => lifetime)
  haveI : IsProbabilityMeasure m := isProbabilityMeasure_map (expired_measurable u).aemeasurable
  have z : (binomLaw (Fin j) m).real {0}=(1-hitProb u)^j := by
    rw [measureReal_def,binomial_mass]
    simp only [Fintype.card_fin,Nat.choose_zero_right,Nat.cast_one,pow_zero,mul_one,one_mul,
      Nat.sub_zero,ENNReal.toReal_pow,ENNReal.toReal_sub_of_le (prob_le_one (μ:=m) (s:={true})) ENNReal.one_ne_top,ENNReal.toReal_one]
    rw [←show m.real {true}=hitProb u from expired_parameter hu]
    rfl
  have zer : P.real (ringCount u ⁻¹' ({0}:Set ℕ))=(1-hitProb u)^j := by
    rw [←map_measureReal_apply (measurable_ring j u) (measurableSet_singleton 0),count_distribution]
    exact z
  have yes : {x : Fin j → ℝ | 0<ringCount u x}=(ringCount u ⁻¹' ({0}:Set ℕ))ᶜ := by
    ext x
    exact Nat.pos_iff_ne_zero
  rw [map_measureReal_apply (first_ordinary_hit_measurable j u) (measurableSet_singleton true)]
  have eq : (firstOrdinaryHit j u) ⁻¹' ({true}:Set Bool)={x : Fin j → ℝ | 0<ringCount u x} ×ˢ ({1}:Set ℕ) := by
    ext w; simp [firstOrdinaryHit,and_comm]
  rw [eq,clockRowLaw,measureReal_prod_prod,yes,measureReal_compl ((measurable_ring j u) (measurableSet_singleton 0)),
    measureReal_univ_eq_one]
  change (1-P.real (ringCount u ⁻¹' ({0}:Set ℕ)))*ν.real {1}=_
  rw [zer,mul_comm]

/-- Joint law of the true leading clock indicators at any one deterministic
rank. The original row retains both its actual exponential lifetimes
and its independent integer threshold. -/
theorem joint_first_ordinary_hits {I : Type*} [Fintype I] (j : I → ℕ) (u : ℝ)
    (ν : I → Measure ℕ) [∀ i,IsProbabilityMeasure (ν i)] :
    let P := Measure.pi (fun i => clockRowLaw (j i) (ν i))
    let b i := (clockRowLaw (j i) (ν i)).map (firstOrdinaryHit (j i) u)
    P.map (fun w i => firstOrdinaryHit (j i) u (w i))=Measure.pi b := by
  intro P b
  letI (i : I) : IsProbabilityMeasure (b i) := isProbabilityMeasure_map (first_ordinary_hit_measurable (j i) u).aemeasurable
  exact (measurePreserving_pi _ _ (f:=fun i => firstOrdinaryHit (j i) u) (fun i => ⟨first_ordinary_hit_measurable (j i) u,rfl⟩)).map_eq

end GTAll.Clocks
