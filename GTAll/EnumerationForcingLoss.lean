import GTAll.ForcedMass
namespace GTAll.Enumeration
open Finset MeasureTheory
open scoped Classical

/-- The exact probability of an avoided history after forcing has the
uniform conditional distribution on the target cylinder. This identity
also holds when the avoided history has zero mass. -/
theorem exact_forced_history_probability {Ω A : Type*} [Fintype Ω] [Nonempty Ω] [Fintype A] [Nonempty A]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] (B G : Set Ω) (e : Ω ≃ B × A) :
    let μ := (PMF.uniformOfFintype Ω).toMeasure
    μ.real (B ∩ G)=μ.real {w | (e w).1.val∈G}/Fintype.card A := by
  classical
  intro μ
  let F : Set Ω := {w | (e w).1.val∈G}
  let v : F ≃ (B ∩ G : Set Ω) × A :=
    { toFun := fun w => (⟨(e w.val).1.val,(e w.val).1.property,w.property⟩,(e w.val).2)
      invFun := fun z => ⟨e.symm (⟨z.1.val,z.1.property.1⟩,z.2),by
        change (e (e.symm _)).1.val∈G
        rw [e.apply_symm_apply]
        exact z.1.property.2⟩
      left_inv := fun w => by apply Subtype.ext; exact e.symm_apply_apply _
      right_inv := fun z => by ext <;> simp }
  have count : (Fintype.card F:ℝ)=(Fintype.card (B∩G : Set Ω):ℝ)*Fintype.card A := by
    exact_mod_cast (Fintype.card_congr v).trans (Fintype.card_prod _ _)
  have mass (S : Set Ω) : μ.real S=(Fintype.card S:ℝ)/Fintype.card Ω := by
    rw [measureReal_def,PMF.toMeasure_uniformOfFintype_apply S MeasurableSet.of_discrete,ENNReal.toReal_div]; simp
  change μ.real (B∩G)=μ.real F/Fintype.card A
  rw [mass,mass,count]
  have a : (Fintype.card A:ℝ)≠0 := by positivity
  rw [mul_div_right_comm _ (Fintype.card A:ℝ),mul_div_cancel_right₀ _ a]
  simp only [←Nat.card_eq_fintype_card]

/-- Only switches creating previously forbidden witnesses cost probability
in the lower bound for the conditional atom. -/
theorem forcing_lower_after_damage {Ω A : Type*} [Fintype Ω] [Nonempty Ω] [Fintype A] [Nonempty A]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] (B G : Set Ω) (e : Ω ≃ B × A) (ε : ℝ) :
    let μ := (PMF.uniformOfFintype Ω).toMeasure
    μ.real {w | w∈G ∧ (e w).1.val∉G}≤ε*μ.real G →
      (1-ε)/Fintype.card A*μ.real G≤μ.real (B∩G) := by
  intro μ bad
  have cover : G⊆{w | (e w).1.val∈G} ∪ {w | w∈G ∧ (e w).1.val∉G} := by
    intro w hw
    by_cases k : (e w).1.val∈G
    · exact Or.inl k
    · exact Or.inr ⟨hw,k⟩
  have prob := (measureReal_mono (μ:=μ) cover).trans (measureReal_union_le _ _)
  rw [exact_forced_history_probability B G e]
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  linarith only [prob,bad]
end GTAll.Enumeration
