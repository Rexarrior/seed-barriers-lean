import GTAll.PrescribedWindowOriginalSeedMixture
import GTAll.PrescribedWindowNormalizedOscillation
import GTAll.PrescribedWindowPhysicalFieldOrigin
import GTAll.CountableMixture

namespace GTAll.Clocks
open MeasureTheory Set Filter Topology GTAll.ClockMargins

local instance jointOscSeedSpace (n : ℕ) : MeasurableSpace (Finset (Fin n)) := ⊤
local instance jointOscSeedDiscrete (n : ℕ) : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩

/-- Uniform section prices lift to the true seed/label/clock probability.
Sections can be arbitrary continuum events, and may include an endpoint
supremum that is not attained. -/
theorem original_seed_outer_bound {n : ℕ} (j : Fin n → ℕ) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    {a : ℕ} (ha : a≤Fintype.card (Fin n)) (E : Finset (Fin n) → Set (∀ i,(Fin (j i) → ℝ) × ℕ))
    {b : ℝ} (uniform : ∀ S,(Measure.pi (fun i => clockRowLaw (j i) ν)).real (E S)≤b) :
    (inputLaw j (fun _ => ν) a ha).real {z | (fun i => (z.2 i,z.1.2 i))∈E z.1.1}≤b := by
  let P := Measure.pi (fun i => clockRowLaw (j i) ν)
  let U := seeds a ha
  letI : IsProbabilityMeasure U := by dsimp [U]; infer_instance
  let A := {p : Finset (Fin n) × (∀ i,(Fin (j i) → ℝ) × ℕ) | p.2∈E p.1}
  have joint := original_seed_row_coordinates j ν a ha
  have bound := (Measure.le_map_apply joint.aemeasurable A).trans_eq (congrArg (fun m => m A) joint.map_eq)
  exact (ENNReal.toReal_mono (measure_ne_top (U.prod P) A) bound).trans (countable_mixture_bound U P E uniform)

noncomputable def originalOrdinaryHeight {n : ℕ} (j : Fin n → ℕ) (ν : Measure ℕ)
    (t d s : ℝ) (z : ClockInput j) := ordinaryField j z.1.1 ν (clockTime (s*t))
      (fun i => (z.2 i,z.1.2 i))/(d*Real.sqrt (n*t))

/-- The oscillation estimate holds after drawing a single original sample
of the exact seeds, threshold marks, and every physical clock. -/
theorem joint_window_oscillation {n : ℕ} (j : Fin n → ℕ) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    {a : ℕ} (ha : a≤Fintype.card (Fin n)) {d t m δ e : ℝ} (np : 0<n) (dp : 0<d) (tp : 0<t)
    (small : 16*t≤1/2) (cap : ∀ i,(j i:ℝ)≤2*d) (thin : ν.real {1}*d≤1)
    (mid : m∈Icc 0 16) (rad : 0≤δ) (ep : 0<e) :
    let H := originalOrdinaryHeight j ν t d
    (inputLaw j (fun _ => ν) a ha).real {z | ∃ s∈Icc 0 16,|s-m|≤δ ∧ e≤|H s z-H m z|}≤2048*δ/e^2 := by
  intro H
  exact original_seed_outer_bound j ν ha _ (fun S => physical_window_oscillation j S ν np dp tp small cap thin mid rad ep)

/-- Global O(1/e²) probability price of the physical leading supremum on
the original joint law, uniformly in every allowed integer seed budget. -/
theorem joint_window_global {n : ℕ} (j : Fin n → ℕ) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    {a : ℕ} (ha : a≤Fintype.card (Fin n)) {d t e : ℝ} (np : 0<n) (dp : 0<d) (tp : 0<t)
    (small : 16*t≤1/2) (cap : ∀ i,(j i:ℝ)≤2*d) (thin : ν.real {1}*d≤1) (ep : 0<e) :
    let H := originalOrdinaryHeight j ν t d
    (inputLaw j (fun _ => ν) a ha).real {z | ∃ s∈Icc 0 16,e≤|H s z|}≤32768/e^2 := by
  intro H
  let P := Measure.pi (fun i => clockRowLaw (j i) ν)
  let U := seeds a ha
  letI : IsProbabilityMeasure U := by dsimp [U]; infer_instance
  have rows := (Measure.quasiMeasurePreserving_snd (μ:=U) (ν:=P)).tendsto_ae (centered_fields_zero j ν)
  have series := (original_seed_row_coordinates j ν a ha).quasiMeasurePreserving.tendsto_ae rows
  let E := {z | ∃ s∈Icc 0 16,|s-0|≤16 ∧ e≤|H s z-H 0 z|}
  have incl : {z | ∃ s∈Icc 0 16,e≤|H s z|} ≤ᵐ[inputLaw j (fun _ => ν) a ha] E := by
    filter_upwards [series] with z good
    rintro ⟨s,hs,h⟩
    have origin : H 0 z=0 := by
      simp only [H,originalOrdinaryHeight,zero_mul,clockTime,sub_zero,Real.log_one,neg_zero,(good z.1.1).1,zero_div]
    refine ⟨s,hs,by simpa only [sub_zero,abs_of_nonneg hs.1] using hs.2,?_⟩
    simpa only [origin,sub_zero] using h
  have paid := joint_window_oscillation j ν ha np dp tp small cap thin
    (show (0:ℝ)∈Icc 0 16 by constructor <;> norm_num) (by norm_num : (0:ℝ)≤16) ep
  exact (ENNReal.toReal_mono (measure_ne_top _ E) (measure_mono_ae incl)).trans (by convert paid using 1; norm_num)

end GTAll.Clocks
