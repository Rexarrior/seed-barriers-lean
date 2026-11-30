import GTAll.ClockReindex
import GTAll.ClockCounts

namespace GTAll.Clocks

open Finset MeasureTheory GTAll.ClockQueue GTAll.ERCenter

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Integrate the integer H used in the stopped queue itself, for a fixed
    half-edge indexing. The averaging includes the fixed-size seed set and
    every clock and threshold. -/
theorem physical_drift {n : ℕ} (d : V → ℕ) (e : Fin n ≃ (Σ i,Fin (d i))) (ν : V → Measure ℕ)
    [∀ i,IsProbabilityMeasure (ν i)] [MeasurableSpace (Finset V)] [DiscreteMeasurableSpace (Finset V)]
    (a : ℕ) (ha : a≤Fintype.card V) (hm : 0<∑ i,(d i:ℝ)) {u : ℝ} (hu : 0≤u) :
    let P := Measure.pi (fun i => clockRowLaw (d i) (ν i))
    let H := fun (w : Finset V × (∀ i,(Fin (d i) → ℝ) × ℕ)) =>
      (inactive (fun z => (e z).1) (fun i => (w.2 i).2) w.1
        (expiredSet (originalTime e (fun i => (w.2 i).1)) u):ℝ)
    let alpha := a/(Fintype.card V:ℝ)
    let M := ∑ i,(d i:ℝ)
    let F := vertexResponse d (fun i => thresholdCDF (ν i)) (hitProb u)
    (∫ w,H w ∂(seeds a ha).prod P)=(1-alpha)*M*(1-hitProb u)*(1-F) ∧
      M*Real.exp (-2*u)-(∫ w,H w ∂(seeds a ha).prod P)=M*(1-hitProb u)*(alpha+(1-alpha)*F-hitProb u) := by
  dsimp only
  simp_rw [original_inactive]
  exact clock_joint_mean d ν a ha hm hu

/-- Reading the original counts from the physical half-edge set gives the
    independent binomial joint law on the full clock-and-threshold row sample. -/
theorem physical_counts {n : ℕ} (d : V → ℕ) (e : Fin n ≃ (Σ i,Fin (d i))) (ν : V → Measure ℕ)
    [∀ i,IsProbabilityMeasure (ν i)] (u : ℝ) :
    (Measure.pi (fun i => clockRowLaw (d i) (ν i))).map
      (fun (w : ∀ i,(Fin (d i) → ℝ) × ℕ) i =>
        (row (fun a => (e a).1) (expiredSet (originalTime e (fun i => (w i).1)) u) i).card)=
      Measure.pi (fun i => GTAll.Marks.binomLaw (Fin (d i)) (lifetime.map (expired u))) := by
  have eq (w : ∀ i,(Fin (d i) → ℝ) × ℕ) (i : V) := (clock_row_identities e (fun i => (w i).1) u i).2
  simp_rw [eq]
  exact joint_count_distribution d u ν

end GTAll.Clocks
