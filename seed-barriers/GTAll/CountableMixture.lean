import GTAll.SeedMixtureBound

namespace GTAll.Clocks

open MeasureTheory Set
open scoped ENNReal

/-- Conditional outer probability for all countably many possible threshold
    lists. The sections need not be measurable to apply this bound. -/
theorem countable_mixture_bound {A B : Type*} [Countable A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (E : A → Set B) {c : ℝ} (bound : ∀ a,ν.real (E a)≤c) :
    (μ.prod ν).real {p : A × B | p.2∈E p.1}≤c := by
  classical
  let U := ⋃ a : A,({a}:Set A) ×ˢ toMeasurable ν (E a)
  have incl : {p : A × B | p.2∈E p.1} ⊆ U := by
    rintro ⟨a,b⟩ hb
    exact mem_iUnion.mpr ⟨a,mem_singleton _,subset_toMeasurable ν _ hb⟩
  have hm : MeasurableSet U := MeasurableSet.iUnion (fun a => (measurableSet_singleton a).prod (measurableSet_toMeasurable _ _))
  have fiber (a : A) : Prod.mk a ⁻¹' U=toMeasurable ν (E a) := by ext b; simp [U]
  have each (a : A) : ν (toMeasurable ν (E a))≤ENNReal.ofReal c := by
    rw [measure_toMeasurable,←ofReal_measureReal (μ:=ν) (s:=E a)]
    exact ENNReal.ofReal_le_ofReal (bound a)
  have prob : (μ.prod ν) U≤ENNReal.ofReal c := by
    rw [Measure.prod_apply hm]; simp_rw [fiber]
    exact (lintegral_mono each).trans_eq (by simp)
  have pos : 0≤c := (measureReal_nonneg (μ:=ν) (s:=E (Classical.arbitrary A))).trans (bound _)
  exact (measureReal_mono incl).trans ((ENNReal.toReal_mono ENNReal.ofReal_ne_top prob).trans_eq (ENNReal.toReal_ofReal pos))

end GTAll.Clocks
