import GTAll.PhysicalTile
import GTAll.ClockClosureTest

namespace GTAll.ClockMargins
open Finset MeasureTheory GTAll.Clocks GTAll.ClockQueue GTAll.Endpoints
set_option autoImplicit false

instance input_probability {n : ℕ} [MeasurableSpace (Finset (Fin n))] [DiscreteMeasurableSpace (Finset (Fin n))]
    (deg : Fin n → ℕ) (ν : Fin n → Measure ℕ) [∀ i,IsProbabilityMeasure (ν i)] (a : ℕ) (ha : a≤Fintype.card (Fin n)) :
    IsProbabilityMeasure (inputLaw deg ν a ha) := by unfold inputLaw; infer_instance

theorem seeds_card_ae {V : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace (Finset V)]
    [DiscreteMeasurableSpace (Finset V)] (a : ℕ) (ha : a≤Fintype.card V) :
    ∀ᵐ s ∂(seeds (V:=V) a ha),s.card=a := by
  classical
  rw [ae_iff]; change (seeds a ha) {s | ¬s.card=a}=0
  rw [seeds,PMF.toMeasure_uniformOfFinset_apply _ _ MeasurableSet.of_discrete]
  simp only [ENNReal.div_eq_zero_iff,Nat.cast_eq_zero,card_eq_zero]
  left; ext s
  simp only [mem_filter,Set.mem_setOf_eq,not_mem_empty,iff_false,not_and,not_not]
  intro hs; exact (mem_powersetCard.mp hs).2

/-- Original clock histories have the correct terminal sign, simultaneously
    for all threshold and seed assignments where at least one seed has a port. -/
theorem path_signs {n k : ℕ} [Nonempty (Fin (endCount k))] {deg : Fin n → ℕ}
    (idx : Fin (endCount k) ≃ (Σ i,Fin (deg i))) :
    ∀ᵐ x ∂Measure.pi (fun i => Measure.pi (fun _ : Fin (deg i) => lifetime)),
    ∀ (R : Fin n → ℕ) (S : Finset (Fin n)),(∃ v,(idx v).1∈S) →
    let z : ClockInput deg := ((S,R),x)
    0<stopped idx z ∧ (∀ u,0≤u → u<stopped idx z → 0≤sampleQueue idx z u) ∧
      sampleQueue idx z (stopped idx z)= -1 := by
  apply ae_all_iff.mpr; intro R
  apply ae_all_iff.mpr; intro S
  by_cases incident : ∃ v,(idx v).1∈S
  · have A := (original_law deg idx).quasiMeasurePreserving.tendsto_ae
      (physical_path (fun v => (idx v).1) R S k (endCount_eq k) incident)
    filter_upwards [A] with x state
    intro _
    obtain ⟨_,pos,_,before,last,_⟩ := state
    dsimp only
    let w := originalTime idx x
    let p := activePrefix (fun v => (idx v).1) R S k ∅ (priorityList (Tuple.sort w))
    let Q := fun u => ((endCount k:ℤ)-1-2*(ringsBy w p u:ℤ))-
      (inactive (fun v => (idx v).1) R S (expiredSet w u):ℤ)
    have exactQ (u) : sampleQueue idx ((S,R),x) u=(Q u:ℝ) := by
      dsimp only [Q,sampleQueue]; push_cast
      rw [original_inactive idx (fun i => (x i,R i)) S u]
      simp only [nonseedRow,ite_not]; rfl
    refine ⟨pos,fun u up lt => ?_,?_⟩
    · rw [exactQ]; exact_mod_cast before u up lt
    · rw [exactQ]; exact_mod_cast last
  · exact Filter.Eventually.of_forall (fun _ h => (incident h).elim)

theorem sample_signs {n k : ℕ} [Nonempty (Fin (endCount k))]
    [MeasurableSpace (Finset (Fin n))] [DiscreteMeasurableSpace (Finset (Fin n))]
    (deg : Fin n → ℕ) (idx : Fin (endCount k) ≃ (Σ i,Fin (deg i)))
    (ν : Fin n → Measure ℕ) [∀ i,IsProbabilityMeasure (ν i)] (a : ℕ) (ha : a≤Fintype.card (Fin n))
    (ap : 0<a) (positive : ∀ i,0<deg i) :
    ∀ᵐ z ∂inputLaw deg ν a ha,0<stopped idx z ∧
      (∀ u,0≤u → u<stopped idx z → 0≤sampleQueue idx z u) ∧ sampleQueue idx z (stopped idx z)= -1 := by
  let S := seeds a ha
  let R := Measure.pi ν
  let P := Measure.pi (fun i => Measure.pi (fun _ : Fin (deg i) => lifetime))
  have seed := (Measure.quasiMeasurePreserving_fst (μ:=S) (ν:=R)).tendsto_ae (seeds_card_ae a ha)
  have labels := (Measure.quasiMeasurePreserving_fst (μ:=S.prod R) (ν:=P)).tendsto_ae seed
  have clock := (Measure.quasiMeasurePreserving_snd (μ:=S.prod R) (ν:=P)).tendsto_ae (path_signs idx)
  filter_upwards [labels,clock] with z size signs
  obtain ⟨v,hv⟩ := card_pos.mp (ap.trans_eq size.symm)
  exact signs z.1.2 z.1.1 ⟨idx.symm ⟨v,⟨0,positive v⟩⟩,by simpa using hv⟩

end GTAll.ClockMargins
