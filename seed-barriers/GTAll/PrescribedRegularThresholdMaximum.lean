import GTAll.PrescribedGaussianDegreeList
namespace GTAll.Prescribed
open Filter Topology Real MeasureTheory Set Finset

/-- For the actual product of independent threshold marks, the chance
that any vertex exceeds a cap is bounded by the sum of the actual
one-vertex tails, without any restriction on threshold support. -/
theorem physical_threshold_maximum_tail {n : ℕ} (ν : Measure ℕ) [IsProbabilityMeasure ν] (k : ℕ) :
    (Measure.pi (fun _ : Fin n => ν)).real {r | ∃ i,k<r i}≤n*ν.real (Ioi k) := by
  classical
  let E (i : Fin n) := {r : Fin n → ℕ | k<r i}
  let P := Measure.pi (fun _ : Fin n => ν)
  have event : {r : Fin n → ℕ | ∃ i,k<r i}=⋃ i,E i := by ext; simp [E]
  have exactMass (i : Fin n) : P.real (E i)=ν.real (Ioi k) := by
    let T (j : Fin n) : Set ℕ := if j=i then Ioi k else Set.univ
    have eq : E i=Set.univ.pi T := by
      ext r
      change k<r i ↔ ∀ j∈(Set.univ:Set (Fin n)),r j∈T j
      constructor
      · intro hi j _
        by_cases h : j=i
        · simpa only [T,h,if_true,Set.mem_Ioi] using hi
        · simp [T,h]
      · intro h; simpa [T] using h i (Set.mem_univ i)
    rw [eq,measureReal_def,measureReal_def]
    change (Measure.pi (fun _ : Fin n => ν) (Set.univ.pi T)).toReal=_
    rw [Measure.pi_pi]
    simp [T,apply_ite]
  rw [event]
  calc P.real (⋃ i,E i) ≤ ∑ i,P.real (E i) := measureReal_iUnion_fintype_le _
       _ = (n:ℝ)*ν.real (Ioi k) := by simp [exactMass,nsmul_eq_mul]

theorem regular_threshold_cap_holds {d : ℕ → ℝ} (ε₀ : ℝ) (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)]
    (tail : Tendsto (fun n : ℕ => (n:ℝ)*(ν n).real (Ioi ⌊(1-ε₀)*d n⌋₊)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (Measure.pi (fun _ : Fin n => ν n)).real {r | ∃ i,⌊(1-ε₀)*d n⌋₊<r i}) atTop (𝓝 0) :=
  squeeze_zero' (.of_forall fun _ => measureReal_nonneg) (.of_forall fun n => physical_threshold_maximum_tail (ν n) _) tail
end GTAll.Prescribed
