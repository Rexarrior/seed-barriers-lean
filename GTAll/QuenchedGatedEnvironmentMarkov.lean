import GTAll.ReferenceEnvironmentFilter
namespace GTAll.Quenched
open Set MeasureTheory Filter Topology

/-- Convert a localized first moment into a statement at a typical
original environment. Outside the admissible gate no moment is charged. -/
theorem observed_nonnegative_gate_limit {Ω : ℕ → Type*} [∀ n,MeasurableSpace (Ω n)]
    (P : ∀ n,Measure (Ω n)) [∀ n,IsProbabilityMeasure (P n)] (A : ∀ n,Set (Ω n))
    (am : ∀ n,MeasurableSet (A n)) (X : (Σ n,Ω n) → ℝ)
    (positive : ∀ n,∀ z∈A n,0≤X ⟨n,z⟩)
    (integrable : ∀ n,IntegrableOn (fun z => X ⟨n,z⟩) (A n) (P n))
    (gate : ∀ᶠ i in environmentFilter P,i.2∈A i.1)
    (price : Tendsto (fun n => ∫ z in A n,X ⟨n,z⟩ ∂P n) atTop (𝓝 0)) :
    Tendsto X (environmentFilter P) (𝓝 0) := by
  classical
  let Y (i : Σ n,Ω n) := (A i.1).indicator (fun z => X ⟨i.1,z⟩) i.2
  have yn (n) (z : Ω n) : 0≤Y ⟨n,z⟩ := by
    by_cases h : z∈A n
    · simpa only [Y,Set.indicator_of_mem h] using positive n z h
    · change 0≤(A n).indicator _ z
      rw [Set.indicator_of_not_mem h]
  have pr : Tendsto Y (environmentFilter P) (𝓝 0) := by
    apply (environment_limit_iff P Y 0).mpr
    intro ε ep
    apply squeeze_zero' (.of_forall fun _ => measureReal_nonneg) _ (by
      simpa only [zero_div] using price.div_const ε)
    apply Eventually.of_forall
    intro n
    simp only [sub_zero,abs_of_nonneg (yn n _)]
    apply (le_div_iff₀ ep).mpr
    rw [mul_comm,←integral_indicator (am n)]
    exact mul_meas_ge_le_integral_of_nonneg (.of_forall (yn n)) ((integrable_indicator_iff (am n)).mpr (integrable n)) ε
  exact pr.congr' (gate.mono fun i hi => Set.indicator_of_mem hi _)
end GTAll.Quenched
