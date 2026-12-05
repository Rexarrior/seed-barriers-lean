import GTAll.QuenchedPrefixObservation
import GTAll.ConditionalFirstPrefix
import Mathlib.Probability.Kernel.CondDistrib

namespace GTAll.ERCenter
open Set MeasureTheory ProbabilityTheory GTAll.Marks GTAll.Clocks GTAll.Quenched GTAll.SeedCoupling

/-- On every positive-mass observation of the threshold labels and induced
ordinary graph, the conditional CDF of the centered first crossing equals
the original joint success ratio for a fresh exact-size seed set. The
center and the integer rounding may vary between observations. -/
theorem selected_prefix_cdf_on_atom {n : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [DiscreteMeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableSpace (Finset (Fin n))] [DiscreteMeasurableSpace (Finset (Fin n))]
    (ν : Measure ℕ) (μ : Measure Bool) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (b : ℕ) (K : PrefixObservation n → ℝ) (w t : ℝ) (wp : 0<w) (o : PrefixObservation n)
    (nonnegative : 0≤K o+t*w) (legal : ⌊K o+t*w⌋₊≤n) :
    let k := ⌊K o+t*w⌋₊
    let σ := seeds (V:=Fin n) k (by simpa only [Fintype.card_fin] using legal)
    let ord := (PMF.uniformOfFintype (Equiv.Perm (Fin n))).toMeasure
    let env := (Measure.pi (fun _ : Fin n => ν)).prod (Measure.pi (fun _ : Address n (Fin n) => μ))
    let P := ord.prod env
    let obs (z : Equiv.Perm (Fin n) × ReferenceInput n) := prefixObservation z.2
    let U (z : Equiv.Perm (Fin n) × ReferenceInput n) := ((firstPrefixHit (graph z.2.2) z.2.1 z.1 b:ℝ)-K (obs z))/w
    let O := {z : ReferenceInput n | prefixObservation z=o}
    (P.map obs) {o}≠0 →
      (condDistrib U obs P o).real (Iic t)=
      (σ.prod env).real {z | z.2∈O ∧ b≤(closure (graph z.2.2) z.2.1 z.1).card}/env.real O := by
  intro k σ ord env P obs U O positive
  have om : Measurable obs := measurable_of_countable _
  have um : Measurable U := measurable_of_countable _
  let A := {z : Finset (Fin n) × ReferenceInput n | z.2∈O ∧ b≤(closure (graph z.2.2) z.2.1 z.1).card}
  have mp : MeasurePreserving (segment legal) ord σ := ⟨measurable_of_countable _,segment_law legal⟩
  have event : (fun z => (obs z,U z)) ⁻¹' ({o} ×ˢ Iic t)=Prod.map (segment legal) id ⁻¹' A := by
    ext z
    change (obs z=o ∧ U z≤t) ↔ (obs z=o ∧ b≤(closure (graph z.2.2) z.2.1 (segment legal z.1)).card)
    apply and_congr_right
    intro seen
    dsimp only [U]
    rw [seen,div_le_iff₀ wp,sub_le_iff_le_add',←Nat.le_floor_iff nonnegative]
    exact first_prefix_hit_iff _ _ _ _ _ legal
  have die : (P.map obs).real {o}=env.real O := by
    rw [map_measureReal_apply om (measurableSet_singleton o)]
    have seen : obs ⁻¹' {o}=Set.univ ×ˢ O := by
      ext z
      simp only [obs,O,Set.mem_preimage,Set.mem_singleton_iff,Set.mem_prod,Set.mem_univ,true_and,Set.mem_setOf_eq]
    rw [seen]
    change (ord.prod env).real (Set.univ ×ˢ O)=env.real O
    rw [measureReal_prod_prod,measureReal_univ_eq_one,one_mul]
  have numerator : (P.map (fun z => (obs z,U z))).real ({o} ×ˢ Iic t)=(σ.prod env).real A := by
    rw [map_measureReal_apply (om.prodMk um) ((measurableSet_singleton _).prod measurableSet_Iic),event]
    exact congrArg ENNReal.toReal ((mp.prod (MeasurePreserving.id env)).measure_preimage A.to_countable.measurableSet.nullMeasurableSet)
  rw [measureReal_def,condDistrib_apply_of_ne_zero um o positive,ENNReal.toReal_mul,ENNReal.toReal_inv]
  change ((P.map obs).real {o})⁻¹*(P.map (fun z => (obs z,U z))).real ({o} ×ˢ Iic t)=_
  rw [die,numerator,div_eq_inv_mul]
end GTAll.ERCenter
