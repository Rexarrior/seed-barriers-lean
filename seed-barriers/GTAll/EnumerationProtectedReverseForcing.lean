import GTAll.EnumerationLockedCylinderPrice
namespace GTAll.Enumeration
open Finset GTAll.Pairing MeasureTheory
open scoped Classical

/-- Work in the original probability space even for an empty locked fibre.
The multiplier counts the free partner labels of the next switch. -/
theorem reverse_count_in_locked_fibre {Ω A : Type*} [Fintype Ω] [Fintype A]
    [Nonempty Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (C B G : Set Ω) (e : C ≃ B × A) (F : Ω → Ω)
    (agrees : ∀ z : C,(e z).1.val=F z.val) :
    let P := (PMF.uniformOfFintype Ω).toMeasure
    P.real (C ∩ G) ≤ Fintype.card A * P.real (B ∩ G) + P.real {z | z∈C ∧ z∈G ∧ F z∉G} := by
  intro P
  let S := {z : Ω | z∈C ∧ F z∈G}
  let v : S ≃ (B∩G : Set Ω) × A :=
    { toFun := fun z =>
        let t : C := ⟨z.val,z.property.1⟩
        (⟨(e t).1.val,(e t).1.property,(agrees t).symm ▸ z.property.2⟩,(e t).2)
      invFun := fun z =>
        let t := e.symm (⟨z.1.val,z.1.property.1⟩,z.2)
        ⟨t.val,t.property,by
          rw [←agrees t]
          change (e (e.symm _)).1.val∈G
          rw [e.apply_symm_apply]
          exact z.1.property.2⟩
      left_inv := fun z => by apply Subtype.ext; exact congrArg (fun t : C => t.val) (e.symm_apply_apply ⟨z.val,z.property.1⟩)
      right_inv := fun z => by ext <;> simp }
  have mass (Q : Set Ω) : P.real Q=(Fintype.card Q:ℝ)/Fintype.card Ω := by
    rw [measureReal_def,PMF.toMeasure_uniformOfFintype_apply Q MeasurableSet.of_discrete,ENNReal.toReal_div]; simp
  have count : (Fintype.card S:ℝ)=(Fintype.card (B∩G : Set Ω):ℝ)*Fintype.card A := by
    exact_mod_cast (Fintype.card_congr v).trans (Fintype.card_prod _ _)
  have same : P.real S=Fintype.card A*P.real (B∩G) := by
    rw [mass,mass]
    simp only [←Nat.card_eq_fintype_card] at count ⊢
    rw [count]; ring
  have cover : C∩G ⊆ S ∪ {z | z∈C ∧ z∈G ∧ F z∉G} := by
    rintro z ⟨c,g⟩
    by_cases yes : F z∈G
    · exact Or.inl ⟨c,yes⟩
    · exact Or.inr ⟨c,g,yes⟩
  exact (measureReal_mono (μ:=P) cover).trans ((measureReal_union_le _ _).trans_eq (by rw [same]))

/-- Absolute loss for a second physical forcing with an arbitrary set of
already locked pairs, with the exact number of remaining partner labels. -/
theorem reverse_forcing_preserving_original_pairs {E : Type*} [Fintype E] [DecidableEq E]
    [Nonempty (Perfect E)] [MeasurableSpace (Perfect E)] [DiscreteMeasurableSpace (Perfect E)]
    (W : Finset (E × E)) {x y : E} (xy : x≠y) (xf : x∉lockedEnds W) (yf : y∉lockedEnds W)
    (G : Set (Perfect E)) :
    let P := (PMF.uniformOfFintype (Perfect E)).toMeasure
    P.real (pairingCylinder W∩G) ≤
      ((Fintype.card E-(lockedEnds W).card-1 : ℕ):ℝ)*P.real (pairingCylinder (insert (x,y) W)∩G) +
        P.real {f | f∈pairingCylinder W ∧ f∈G ∧ force x y f∉G} := by
  intro P
  let A := {a : E // a≠x ∧ a∉lockedEnds W}
  let e := forceWithLockedPairs W x y xy xf yf
  have count : Fintype.card A=Fintype.card E-(lockedEnds W).card-1 := locked_free_partner_count W x xf
  dsimp only [A] at count
  have raw := reverse_count_in_locked_fibre (pairingCylinder W) (pairingCylinder (insert (x,y) W))
    G e (force x y) (fun _ => rfl)
  dsimp only at raw
  simp only [←Nat.card_eq_fintype_card] at raw count ⊢
  rw [count] at raw
  exact raw
end GTAll.Enumeration
