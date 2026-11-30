import GTAll.QuenchedOriginalAtomClosureStatistic
import GTAll.QuenchedObservedLateBand
namespace GTAll.ERCenter
open Set MeasureTheory ProbabilityTheory GTAll.Quenched GTAll.Marks GTAll.Clocks GTAll.Service GTAll.SeedCoupling
open scoped Classical

/-- All terminal sizes at an observation-selected permutation prefix. The
conditional distribution on each positive observation agrees on every set
with the exact-size seed and original free-edge law. -/
theorem observed_prefix_terminal_size_law {n : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [DiscreteMeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableSpace (Finset (Fin n))] [DiscreteMeasurableSpace (Finset (Fin n))]
    (ν : Measure ℕ) (μ : Measure Bool) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (k : PrefixObservation n → Fin (n+1)) (J : Set ℕ)
    (r : Fin n → ℕ) (positive : ∀ v,0<r v) (H : SimpleGraph (Ordinary r)) :
    let o : PrefixObservation n := ⟨r,H⟩
    let σ := seeds (V:=Fin n) (k o).val (by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ (k o).isLt)
    let U := (PMF.uniformOfFintype (Equiv.Perm (Fin n))).toMeasure
    let env := (Measure.pi (fun _ : Fin n => ν)).prod (Measure.pi (fun _ : Address n (Fin n) => μ))
    let P := U.prod env
    let obs (z : Equiv.Perm (Fin n) × ReferenceInput n) := prefixObservation z.2
    let size (z : Equiv.Perm (Fin n) × ReferenceInput n) :=
      (closure (graph z.2.2) z.2.1 (imageSet (prefixTemplate (k (obs z))) z.1)).card
    let D := randomEdges (Finset.univ.filter (fun v => 2≤r v))
    let Q := Measure.pi (fun _ : ↥D => μ)
    (P.map obs) {o}≠0 → (condDistrib size obs P o).real J=
      (σ.prod Q).real {z | (closure (graphFromObservation r H z.2) r z.1).card∈J} := by
  intro o σ U env P obs size D Q pos
  let A := {z : Finset (Fin n) × ReferenceInput n | prefixObservation z.2=o ∧ (closure (graph z.2.2) z.2.1 z.1).card∈J}
  let O := {z : ReferenceInput n | prefixObservation z=o}
  let seed (p : Equiv.Perm (Fin n)) := imageSet (prefixTemplate (k o)) p
  have preserved : MeasurePreserving seed U σ := ⟨measurable_of_countable _,original_prefix_seed_law (k o)⟩
  have om : Measurable obs := measurable_of_countable _
  have sm : Measurable size := measurable_of_countable _
  have cylinder : obs ⁻¹' {o}=Set.univ ×ˢ O := by
    ext z; exact ⟨fun h => ⟨trivial,h⟩,fun h => h.2⟩
  have die : (P.map obs).real {o}=env.real O := by
    rw [map_measureReal_apply om (measurableSet_singleton o),cylinder]
    change (U.prod env).real (Set.univ ×ˢ O)=env.real O
    rw [measureReal_prod_prod,measureReal_univ_eq_one,one_mul]
  have event : (fun z => (obs z,size z)) ⁻¹' ({o} ×ˢ J)=Prod.map seed id ⁻¹' A := by
    ext z
    change (obs z=o ∧ size z∈J) ↔ (obs z=o ∧ (closure (graph z.2.2) z.2.1 (seed z.1)).card∈J)
    apply and_congr_right
    intro same
    simp only [size,same,seed]
  have jm : (P.map (fun z => (obs z,size z))).real ({o} ×ˢ J)=(σ.prod env).real A := by
    rw [map_measureReal_apply (om.prodMk sm) ((measurableSet_singleton _).prod J.to_countable.measurableSet),event]
    exact congrArg ENNReal.toReal ((preserved.prod (MeasurePreserving.id env)).measure_preimage A.to_countable.measurableSet.nullMeasurableSet)
  have nz : env.real O≠0 := die ▸ ENNReal.toReal_ne_zero.mpr ⟨pos,measure_ne_top _ _⟩
  have factor := original_closure_size_observation_mass ν μ σ J r positive H
  change (σ.prod env).real A=env.real O*_ at factor
  rw [measureReal_def,condDistrib_apply_of_ne_zero sm o pos,ENNReal.toReal_mul,ENNReal.toReal_inv]
  change ((P.map obs).real {o})⁻¹*(P.map (fun z => (obs z,size z))).real ({o} ×ˢ J)=_
  rw [die,jm,factor,←mul_assoc,inv_mul_cancel₀ nz,one_mul]
end GTAll.ERCenter
