import GTAll.PrescribedObservedSurvival
import GTAll.PhysicalSigns
namespace GTAll.ClockMargins
open MeasureTheory Finset GTAll.Clocks GTAll.ClockQueue

/-- Almost surely both the empty seed set and strictly positive original
labels hold simultaneously on the physical input law. -/
theorem empty_seed_physical_support {n : ℕ} [MeasurableSpace (Finset (Fin n))]
    [DiscreteMeasurableSpace (Finset (Fin n))] (j : Fin n → ℕ) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (zero : ν.real {0}=0) :
    ∀ᵐ z ∂inputLaw j (fun _ => ν) 0 (Nat.zero_le _),z.1.1=∅ ∧ ∀ v,0<z.1.2 v := by
  classical
  let U := seeds (V:=Fin n) 0 (Nat.zero_le _)
  let J := Measure.pi (fun _ : Fin n => ν)
  let T := Measure.pi (fun i => Measure.pi (fun _ : Fin (j i) => lifetime))
  have a : ∀ᵐ v ∂ν,0<v := by
    rw [ae_iff]
    have eq : {v : ℕ | ¬0<v}={0} := by ext v; simp
    rw [eq]
    exact (measureReal_eq_zero_iff).mp zero
  have b : ∀ᵐ r ∂J,∀ v,0<r v := ae_all_iff.mpr (fun v => (Measure.tendsto_eval_ae_ae (μ:=fun _ : Fin n => ν) (i:=v)).eventually a)
  have init : ∀ᵐ z ∂U.prod J,z.1.card=0 := (Measure.quasiMeasurePreserving_fst (μ:=U) (ν:=J)).tendsto_ae
    (seeds_card_ae (V:=Fin n) 0 (Nat.zero_le _))
  have pos : ∀ᵐ z ∂U.prod J,∀ i,0<z.2 i := (Measure.quasiMeasurePreserving_snd (μ:=U) (ν:=J)).tendsto_ae b
  change ∀ᵐ z ∂(U.prod J).prod T,z.1.1=∅ ∧ ∀ v,0<z.1.2 v
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=U.prod J) (ν:=T)).tendsto_ae (init.and pos)] with z entry
  change z.1.1.card=0 ∧ (∀ v,0<z.1.2 v) at entry
  exact ⟨Finset.card_eq_zero.mp entry.1,entry.2⟩

/-- Starting from zero seeds and positive thresholds, the physical event
of positive-time survival has probability zero, also before conditioning
on a terminal simple matching. No graph enumeration is required. -/
theorem original_empty_seed_stops {n k : ℕ} [Nonempty (Fin (endCount k))]
    [MeasurableSpace (Finset (Fin n))] [DiscreteMeasurableSpace (Finset (Fin n))]
    (j : Fin n → ℕ) (idx : Fin (endCount k) ≃ (Σ i,Fin (j i))) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (zero : ν.real {0}=0) :
    ∀ᵐ z ∂inputLaw j (fun _ => ν) 0 (Nat.zero_le _),stopped idx z=0 := by
  classical
  filter_upwards [empty_seed_physical_support j ν zero] with z entry
  have no (v) : v∉active (fun e => (idx e).1) z.1.2 z.1.1 ∅ := by
    simp only [active,entry.1,empty_union,mem_filter,mem_univ,true_and,row,filter_empty,card_empty]
    exact not_le.mpr (entry.2 v)
  unfold stopped haltTime
  cases k with
  | zero => rfl
  | succ t => simp only [activePrefix,if_neg (no _),finish,List.foldl_nil]

end GTAll.ClockMargins
