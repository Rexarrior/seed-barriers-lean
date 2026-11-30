import GTAll.ClockConditioning

namespace GTAll.Clocks

open MeasureTheory Finset Set GTAll.Pairing

/-- A countable random initial assignment and its clock experiment. -/
theorem joint_assignment_event {σ Ω : Type*} [MeasurableSpace σ] [Countable σ]
    [MeasurableSingletonClass σ] [MeasurableSpace Ω] (μ : Measure σ) [IsProbabilityMeasure μ]
    (P : Measure Ω) [IsProbabilityMeasure P] (D : Set σ) (E : σ → Set Ω)
    (meas : ∀ h,MeasurableSet (E h)) (c : ℝ) (mass : ∀ h,P.real (E h)=c) :
    (μ.prod P).real {w | w.1∈D ∧ w.2∈E w.1}=μ.real D*c := by
  classical
  let T := {w : σ × Ω | w.1∈D ∧ w.2∈E w.1}
  have hm : MeasurableSet T := by
    have eq : T=⋃ h∈D,({h}:Set σ) ×ˢ E h := by ext w; simp [T]
    rw [eq]; exact MeasurableSet.biUnion (Set.to_countable D) (fun h _ => (measurableSet_singleton h).prod (meas h))
  have ms (h : σ) : P (Prod.mk h ⁻¹' T)=D.indicator (fun _ => ENNReal.ofReal c) h := by
    by_cases hd : h∈D
    · have eq : Prod.mk h ⁻¹' T=E h := by ext x; simp [T,hd]
      rw [eq,indicator_of_mem hd,← mass h,ofReal_measureReal]
    · have eq : Prod.mk h ⁻¹' T=∅ := by ext x; simp [T,hd]
      rw [eq,measure_empty,indicator_of_not_mem hd]
  change ((μ.prod P) T).toReal=_
  rw [Measure.prod_apply hm]
  simp_rw [ms]
  rw [lintegral_indicator_const D.to_countable.measurableSet,ENNReal.toReal_mul]
  by_cases ex : Nonempty σ
  · obtain ⟨h⟩ := ex
    rw [ENNReal.toReal_ofReal (by rw [←mass h]; exact measureReal_nonneg)]
    exact mul_comm _ _
  · have : D=∅ := by ext h; exact (ex ⟨h⟩).elim
    simp [this]

/-- Conditioning the physical matching to lie in a fixed family (e.g. all simple
    matchings for a fixed degree sequence) preserves the original assignment law
    whenever the conditioning event has positive probability. -/
theorem conditional_assignments {n : ℕ} {σ : Type*} [MeasurableSpace σ] [Countable σ]
    [MeasurableSingletonClass σ] (μ : Measure σ) [IsProbabilityMeasure μ]
    (reserve : σ → Finset (Fin n) → Fin n) (update : σ → Fin n → Fin n → σ)
    (valid : ∀ h S,S.Nonempty → reserve h S∈S) (k : ℕ)
    (B : Finset (Fin n → Fin n)) (even : n=2*k) (mates : ∀ f∈B,Mate univ f)
    (positive : B.Nonempty) (D : Set σ) :
    let P := Measure.pi (fun _ : Fin n => lifetime)
    let E := fun h => ⋃ f∈B,{w : Fin n → ℝ |
      ∀ e∈schedule reserve update k h (priorityList (Tuple.sort w)),f e.1=e.2}
    (μ.prod P).real {w | w.1∈D ∧ w.2∈E w.1}/(μ.prod P).real {w | w.2∈E w.1}=μ.real D := by
  let P := Measure.pi (fun _ : Fin n => lifetime)
  let E := fun (h : σ) => ⋃ f∈B,{w : Fin n → ℝ |
    ∀ e∈schedule reserve update k h (priorityList (Tuple.sort w)),f e.1=e.2}
  let c := (B.card:ℝ)*((Nat.doubleFactorial (2*k):ℝ)/n.factorial)
  have mass (h : σ) : P.real (E h)=c := matching_event_probability reserve update valid k h B even mates
  have meas (h : σ) : MeasurableSet (E h) := B.measurableSet_biUnion (fun f _ => mate_event_measurable reserve update k h f)
  have joint := joint_assignment_event μ P D E meas c mass
  have marginal := joint_assignment_event μ P Set.univ E meas c mass
  simp at marginal
  change (μ.prod P).real {w | w.1∈D ∧ w.2∈E w.1}/(μ.prod P).real {w | w.2∈E w.1}=_
  rw [joint,marginal]
  have hc : 0<c := mul_pos (by exact_mod_cast Finset.card_pos.mpr positive)
    (div_pos (by exact_mod_cast Nat.doubleFactorial_pos _) (by exact_mod_cast Nat.factorial_pos _))
  exact mul_div_cancel_right₀ _ hc.ne'

end GTAll.Clocks
