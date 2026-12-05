import GTAll.ReferenceEnvironmentData

namespace GTAll.Quenched
open Filter MeasureTheory GTAll.Marks

/-- Exactly the data exposed as ℋ. Other original edges are absent from
this type, including all pairs with a nonordinary endpoint. -/
structure ObservedEnvironment (n : ℕ) where
  thresholds : Fin n → ℕ
  ordinaryGraph : SimpleGraph (Ordinary thresholds)

instance (n : ℕ) : MeasurableSpace (ObservedEnvironment n) := ⊤
instance (n : ℕ) : DiscreteMeasurableSpace (ObservedEnvironment n) := ⟨fun _ => trivial⟩

noncomputable def observeEnvironment {n : ℕ} (z : ReferenceInput n) : ObservedEnvironment n :=
  ⟨z.1,(graph z.2).induce {v | z.1 v=1}⟩

noncomputable def observedEnvironmentLaw (ν : ℕ → Measure ℕ) (μ : ℕ → Measure Bool) (n : ℕ) :=
  (referenceEnvironmentLaw ν μ n).map observeEnvironment

instance (ν : ℕ → Measure ℕ) (μ : ℕ → Measure Bool) [∀ n,IsProbabilityMeasure (ν n)] [∀ n,IsProbabilityMeasure (μ n)]
    (n : ℕ) : IsProbabilityMeasure (observedEnvironmentLaw ν μ n) :=
  isProbabilityMeasure_map (measurable_of_countable _).aemeasurable

/-- Push the convergence-in-probability filter exactly onto the
thresholds and the induced ordinary graph. This identity applies to
topological-valued observations, including random probability laws. -/
theorem observed_environment_filter (ν : ℕ → Measure ℕ) (μ : ℕ → Measure Bool)
    [∀ n,IsProbabilityMeasure (ν n)] [∀ n,IsProbabilityMeasure (μ n)] :
    Filter.map (fun e : EnvironmentPoint => (⟨e.1,observeEnvironment e.2⟩ : (n : ℕ) × ObservedEnvironment n))
      (environmentFilter (referenceEnvironmentLaw ν μ)) = environmentFilter (observedEnvironmentLaw ν μ) := by
  apply Filter.ext
  intro s
  change Tendsto (fun n => (referenceEnvironmentLaw ν μ n).real {x | (⟨n,observeEnvironment x⟩ : (n : ℕ) × ObservedEnvironment n)∉s}) atTop (nhds 0) ↔
    Tendsto (fun n => (observedEnvironmentLaw ν μ n).real {x | (⟨n,x⟩ : (n : ℕ) × ObservedEnvironment n)∉s}) atTop (nhds 0)
  have id (n : ℕ) : (observedEnvironmentLaw ν μ n).real {x | (⟨n,x⟩ : (n : ℕ) × ObservedEnvironment n)∉s} =
      (referenceEnvironmentLaw ν μ n).real {x | (⟨n,observeEnvironment x⟩ : (n : ℕ) × ObservedEnvironment n)∉s} :=
    map_measureReal_apply (measurable_of_countable _) MeasurableSet.of_discrete
  simp only [id]

theorem observed_environment_limit_iff {X : Type*} (ν : ℕ → Measure ℕ) (μ : ℕ → Measure Bool)
    [∀ n,IsProbabilityMeasure (ν n)] [∀ n,IsProbabilityMeasure (μ n)]
    (f : ((n : ℕ) × ObservedEnvironment n) → X) (target : Filter X) :
    Tendsto f (environmentFilter (observedEnvironmentLaw ν μ)) target ↔
      Tendsto (fun e : EnvironmentPoint => f ⟨e.1,observeEnvironment e.2⟩)
        (environmentFilter (referenceEnvironmentLaw ν μ)) target := by
  rw [←observed_environment_filter ν μ]
  exact tendsto_map'_iff
end GTAll.Quenched
