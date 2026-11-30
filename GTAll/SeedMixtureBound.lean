import GTAll.SeedProfile

namespace GTAll.Clocks

open MeasureTheory Finset

/-- Uniform conditional outer probability over a finite first coordinate. -/
theorem finite_mixture_bound {A B : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace B] (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (E : A → Set B) {c : ℝ} (bound : ∀ a,ν.real (E a)≤c) :
    (μ.prod ν).real {p : A × B | p.2∈E p.1}≤c := by
  have inc : {p : A × B | p.2∈E p.1} ⊆ ⋃ a : A,({a}:Set A) ×ˢ E a := by
    rintro ⟨a,b⟩ h
    exact Set.mem_iUnion.mpr ⟨a,Set.mem_singleton _,h⟩
  apply (measureReal_mono inc).trans ((measureReal_iUnion_fintype_le _).trans ?_)
  simp only [measureReal_prod_prod]
  apply (sum_le_sum (s:=univ) (fun a _ => mul_le_mul_of_nonneg_left (bound a) measureReal_nonneg)).trans_eq
  rw [←sum_mul,sum_measureReal_singleton]; simp

end GTAll.Clocks
