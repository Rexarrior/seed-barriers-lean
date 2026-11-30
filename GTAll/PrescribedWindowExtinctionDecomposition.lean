import GTAll.PrescribedWindowHeightDecomposition
import GTAll.PrescribedWindowOriginalSeedMixture

namespace GTAll.ClockMargins
open MeasureTheory Finset Set Filter GTAll.Clocks GTAll.ClockQueue

local instance extinctionSeedSpace (n : ℕ) : MeasurableSpace (Finset (Fin n)) := ⊤
local instance extinctionSeedDiscrete (n : ℕ) : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩

noncomputable def originalFreeDeviation {n k : ℕ} [Nonempty (Fin (endCount k))] {j : Fin n → ℕ}
    (idx : Fin (endCount k) ≃ (Σ i,Fin (j i))) (z : ClockInput j) (u : ℝ) : ℝ :=
  let time := originalTime idx z.2
  let p := activePrefix (fun v => (idx v).1) z.1.2 z.1.1 k ∅ (priorityList (Tuple.sort time))
  (endCount k:ℝ)-1-2*(ringsBy time p u:ℝ)-(endCount k:ℝ)*Real.exp (-2*u)

/-- Simultaneous throughout physical time, including the actual extinction:
the observed queue minus unconditional drift has precisely four signed
errors on the same original threshold/clock/seed input. -/
theorem original_queue_four_errors {n k : ℕ} [Nonempty (Fin (endCount k))]
    (j : Fin n → ℕ) (idx : Fin (endCount k) ≃ (Σ i,Fin (j i))) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (zero : ν.real {0}=0) (a : ℕ) (ha : a≤Fintype.card (Fin n)) :
    ∀ᵐ z ∂inputLaw j (fun _ => ν) a ha,∀ u : ℝ,
      let rows := fun i => (z.2 i,z.1.2 i)
      sampleQueue idx z u-testDrift (k:=k) j (fun _ => ν) a u =
        originalFreeDeviation idx z u+ordinaryField j z.1.1 ν u rows+residualField j z.1.1 ν u rows-
         (inactiveProfile j (fun _ => ν) z.1.1 u-meanProfile j (fun _ => ν) a u) := by
  let J := Measure.pi (fun i => clockRowLaw (j i) ν)
  let U := seeds a ha
  letI : IsProbabilityMeasure U := by dsimp [U]; infer_instance
  have joint := original_seed_row_coordinates j ν a ha
  have fields := joint.quasiMeasurePreserving.tendsto_ae
    ((Measure.quasiMeasurePreserving_snd (μ:=U) (ν:=J)).tendsto_ae (physical_latent_height_decomposition j ν zero))
  have cardinal := joint.quasiMeasurePreserving.tendsto_ae
    ((Measure.quasiMeasurePreserving_fst (μ:=U) (ν:=J)).tendsto_ae (seeds_card_ae (V:=Fin n) a ha))
  filter_upwards [fields,cardinal] with z f card
  intro u rows
  have id := f z.1.1 u ((endCount k:ℝ)*Real.exp (-2*u))
  change z.1.1.card=a at card
  change (endCount k:ℝ)*Real.exp (-2*u)-(∑ i,nonseedRow j z.1.1 u i (rows i))=(_-meanProfile j (fun _ => ν) z.1.1.card u)+_+_-_ at id
  rw [card] at id
  dsimp only [sampleQueue,testDrift,originalFreeDeviation]
  linarith only [id]

/-- If a tile with positive deterministic margin contains the actual stop,
one of its four physical errors exceeds one fourth of the margin at that
same time. This assertion only reads the queue at extinction. -/
theorem positive_margin_stop_error {n k : ℕ} [Nonempty (Fin (endCount k))]
    (j : Fin n → ℕ) (idx : Fin (endCount k) ≃ (Σ i,Fin (j i))) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (zero : ν.real {0}=0) (a : ℕ) (ha : a≤Fintype.card (Fin n))
    (ap : 0<a) (jp : ∀ i,0<j i) :
    ∀ᵐ z ∂inputLaw j (fun _ => ν) a ha,∀ l r e : ℝ,
      (∀ u∈Icc l r,4*e≤testDrift (k:=k) j (fun _ => ν) a u) →
      let τ := stopped idx z
      let S := z.1.1
      let rows := fun i => (z.2 i,z.1.2 i)
      τ∈Icc l r → e< |originalFreeDeviation idx z τ| ∨ e< |ordinaryField j S ν τ rows| ∨
        e< |residualField j S ν τ rows| ∨ e< |inactiveProfile j (fun _ => ν) S τ-meanProfile j (fun _ => ν) a τ| := by
  filter_upwards [original_queue_four_errors j idx ν zero a ha,sample_signs j idx (fun _ => ν) a ha ap jp] with z f sign
  intro l r e margin τ S rows mem
  have atStop := f τ
  rw [sign.2.2] at atStop
  have D := margin τ mem
  by_contra! all
  obtain ⟨F,A,Z,E⟩ := all
  linarith only [atStop,D,(abs_le.mp F).1,(abs_le.mp A).1,(abs_le.mp Z).1,(abs_le.mp E).2]

end GTAll.ClockMargins
