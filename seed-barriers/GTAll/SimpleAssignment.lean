import GTAll.ConditionalLabels

namespace GTAll.Clocks

open MeasureTheory Finset Set GTAll.Pairing

structure SimpleEnds {E V : Type*} (owner : E → V) (f : E → E) : Prop where
  noLoop : ∀ e,owner e≠owner (f e)
  noParallel : ∀ ⦃e e'⦄,owner e=owner e' → owner (f e)=owner (f e') → e=e'

/-- All simple pairings for a fixed degree list, represented by its half-edge owner map. -/
noncomputable def simpleMates {n : ℕ} {V : Type*} (owner : Fin n → V) : Finset (Fin n → Fin n) := by
  classical
  exact univ.filter (fun f => Mate univ f ∧ SimpleEnds owner f)

/-- Keeping only simple completions leaves every measurable event in the seed
    and threshold assignment with its original probability. -/
theorem simple_conditioning {n : ℕ} {σ V : Type*} [MeasurableSpace σ] [Countable σ]
    [MeasurableSingletonClass σ] (μ : Measure σ) [IsProbabilityMeasure μ]
    (owner : Fin n → V) (reserve : σ → Finset (Fin n) → Fin n) (update : σ → Fin n → Fin n → σ)
    (valid : ∀ h S,S.Nonempty → reserve h S∈S) (k : ℕ) (even : n=2*k)
    (graphical : ∃ f,Mate univ f ∧ SimpleEnds owner f) (D : Set σ) :
    let P := Measure.pi (fun _ : Fin n => lifetime)
    let simple := fun h => ⋃ f∈simpleMates owner,{w : Fin n → ℝ |
      ∀ e∈schedule reserve update k h (priorityList (Tuple.sort w)),f e.1=e.2}
    (μ.prod P).real {w | w.1∈D ∧ w.2∈simple w.1}/(μ.prod P).real {w | w.2∈simple w.1}=μ.real D := by
  classical
  apply conditional_assignments μ reserve update valid k (simpleMates owner) even _ _ D
  · intro f hf
    simp only [simpleMates,mem_filter,mem_univ,true_and] at hf
    exact hf.2.1
  · obtain ⟨f,hm⟩ := graphical
    exact ⟨f,by simpa [simpleMates] using hm⟩

end GTAll.Clocks
