import GTAll.EnumerationResidualCompletions
namespace GTAll.Enumeration
open Finset MeasureTheory GTAll.Pairing
open scoped Classical
variable {E : Type*} [Fintype E] [DecidableEq E]

private theorem pairing_uniform_event {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (A : Set α) :
    (PMF.uniformOfFintype α).toMeasure.real A=(Nat.card A:ℝ)/Nat.card α := by
  classical
  rw [measureReal_def,PMF.toMeasure_uniformOfFintype_apply A MeasurableSet.of_discrete,ENNReal.toReal_div]
  simp only [ENNReal.toReal_natCast,Nat.card_eq_fintype_card]

/-- Exact conditional probability of any residual event given a fixed
positive-probability transcript. The numerator and denominator on the
left belong to the original, uniform perfect pairing on all ends. -/
theorem conditional_original_residual_pairing (f : Perfect E) (L : Finset E)
    (closed : ∀ i∈L,f.val i∈L)
    [MeasurableSpace (Perfect E)] [DiscreteMeasurableSpace (Perfect E)]
    [MeasurableSpace (Perfect ↥(Lᶜ))] [DiscreteMeasurableSpace (Perfect ↥(Lᶜ))]
    (A : Set (Perfect ↥(Lᶜ))) :
    let B := {g : Perfect E | ∀ i∈L,g.val i=f.val i}
    let e := completionsAtLockedEnds f L closed
    letI : Nonempty (Perfect E) := ⟨f⟩
    letI : Nonempty (Perfect ↥(Lᶜ)) := ⟨e ⟨f,fun _ _ => rfl⟩⟩
    let P := (PMF.uniformOfFintype (Perfect E)).toMeasure
    let R := (PMF.uniformOfFintype (Perfect ↥(Lᶜ))).toMeasure
    let good := {g : Perfect E | ∃ h : g∈B,e ⟨g,h⟩∈A}
    0<P.real B ∧ P.real good/P.real B=R.real A := by
  classical
  intro B e P R good
  letI : Nonempty (Perfect E) := ⟨f⟩
  letI : Nonempty (Perfect ↥(Lᶜ)) := ⟨e ⟨f,fun _ _ => rfl⟩⟩
  letI : Nonempty B := ⟨⟨f,fun _ _ => rfl⟩⟩
  let split : good ≃ {g : B // e g∈A} :=
    { toFun := fun g => ⟨⟨g.val,g.property.choose⟩,g.property.choose_spec⟩
      invFun := fun t => ⟨t.val.val,t.val.property,t.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  obtain ⟨num,den⟩ := conditional_residual_event_card f L closed A
  have cb : 0<(Nat.card B:ℝ) := by exact_mod_cast Nat.card_pos
  have ce : 0<(Nat.card (Perfect E):ℝ) := by exact_mod_cast Nat.card_pos
  have eq : Nat.card good=Nat.card A := (Nat.card_congr split).trans num
  simp only [P,R,pairing_uniform_event,eq]
  refine ⟨div_pos cb ce,?_⟩
  change (Nat.card A:ℝ)/Nat.card (Perfect E)/((Nat.card B:ℝ)/Nat.card (Perfect E))=_
  rw [div_div_div_cancel_right₀ ce.ne']
  exact congrArg (fun m : ℕ => (Nat.card A:ℝ)/m) den
end GTAll.Enumeration
