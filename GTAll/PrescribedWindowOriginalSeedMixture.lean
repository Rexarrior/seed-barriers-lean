import GTAll.AnnealedFiniteMixtureLimit
import GTAll.AnnealedPermutationBudgets
import GTAll.PhysicalSigns

namespace GTAll.Clocks
open MeasureTheory Finset Filter Topology GTAll.ERCenter GTAll.SeedCoupling GTAll.ClockMargins

local instance realClockSeedSpace (n : ℕ) : MeasurableSpace (Finset (Fin n)) := ⊤
local instance realClockSeedDiscrete (n : ℕ) : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩
local instance realClockPermutationSpace (n : ℕ) : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
local instance realClockPermutationDiscrete (n : ℕ) : DiscreteMeasurableSpace (Equiv.Perm (Fin n)) := ⟨fun _ => trivial⟩

theorem original_seed_row_coordinates {n : ℕ} (j : Fin n → ℕ) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (a : ℕ) (ha : a≤Fintype.card (Fin n)) :
    MeasurePreserving (fun z : GTAll.ClockMargins.ClockInput j => (z.1.1,fun i => (z.2 i,z.1.2 i)))
      (inputLaw j (fun _ => ν) a ha) ((seeds a ha).prod (Measure.pi (fun i => clockRowLaw (j i) ν))) := by
  let R := Measure.pi (fun _ : Fin n => ν)
  let C := Measure.pi (fun i => Measure.pi (fun _ : Fin (j i) => lifetime))
  let S := seeds a ha
  have swap : MeasurePreserving Prod.swap (R.prod C) (C.prod R) := Measure.measurePreserving_swap
  exact ((MeasurePreserving.id S).prod ((clock_threshold_rows j (fun _ => ν)).comp swap)).comp
    (measurePreserving_prodAssoc S R C)

private theorem fibers_measurable {A Ω : Type*} [Countable A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace Ω] (E : A → Set Ω) (m : ∀ a,MeasurableSet (E a)) :
    MeasurableSet {z : A × Ω | z.2∈E z.1} := by
  have eq : {z : A × Ω | z.2∈E z.1}=⋃ a,({a}:Set A) ×ˢ E a := by ext z; simp
  rw [eq]
  exact MeasurableSet.iUnion (fun a => (measurableSet_singleton a).prod (m a))

/-- Integrate a law valid for every sequence of fixed seed identities over
the original exact uniform seed sample, keeping its original thresholds and
clocks in the same sample space. -/
theorem original_clock_seed_limit (j : ∀ n,Fin n → ℕ) (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)]
    (a : ∀ n,Fin (n+1)) (E : ∀ n,Finset (Fin n) → Set (∀ i,(Fin (j n i) → ℝ) × ℕ))
    (meas : ∀ n S,MeasurableSet (E n S)) (v : ℝ)
    (fixed : ∀ S : ∀ n,Finset (Fin n),(∀ n,(S n).card=(a n).val) →
      Tendsto (fun n => (Measure.pi (fun i => clockRowLaw (j n i) (ν n))).real (E n (S n))) atTop (𝓝 v)) :
    Tendsto (fun n => (inputLaw (j n) (fun _ => ν n) (a n)
        (by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ (a n).isLt)).real
          {z | (fun i => (z.2 i,z.1.2 i))∈E n z.1.1}) atTop (𝓝 v) := by
  let Ω n := ∀ i,(Fin (j n i) → ℝ) × ℕ
  let J n := Measure.pi (fun i => clockRowLaw (j n i) (ν n))
  let U n := (PMF.uniformOfFintype (Equiv.Perm (Fin n))).toMeasure
  let S n := imageSet (prefixTemplate (a n))
  let Q n (p : Equiv.Perm (Fin n)) := E n (S n p)
  letI (n : ℕ) : IsProbabilityMeasure (U n) := by dsimp [U]; infer_instance
  letI (n : ℕ) : IsProbabilityMeasure (J n) := by dsimp [J]; infer_instance
  have condition (p : ∀ n,Equiv.Perm (Fin n)) := fixed (fun n => S n (p n))
    (fun n => by simp only [S,imageSet,Finset.card_map,prefix_template_card])
  have mix := triangular_finite_mixture_limit U J Q (fun n p => meas n (S n p))
    (fun n => fibers_measurable (Q n) (fun p => meas n (S n p))) v condition
  refine mix.congr' (.of_forall fun n => ?_)
  have ha : (a n).val≤Fintype.card (Fin n) := by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ (a n).isLt
  have mp : MeasurePreserving (S n) (U n) (seeds (a n) ha) := ⟨measurable_of_countable _,original_prefix_seed_law (a n)⟩
  let A := {z : Finset (Fin n) × Ω n | z.2∈E n z.1}
  have mA : MeasurableSet A := fibers_measurable (E n) (meas n)
  have left := (mp.prod (MeasurePreserving.id (J n))).measure_preimage mA.nullMeasurableSet
  have right := (original_seed_row_coordinates (j n) (ν n) _ ha).measure_preimage mA.nullMeasurableSet
  exact congrArg ENNReal.toReal (left.trans right.symm)

end GTAll.Clocks
