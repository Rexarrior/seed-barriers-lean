import GTAll.EnumerationArbitraryProtectedSwitch
import GTAll.MatchingDefects
namespace GTAll.Enumeration
open Finset GTAll.Pairing MeasureTheory
open scoped Classical
variable {E V : Type*} [Fintype E] [DecidableEq E]

/-- One more prescribed edge in the true matching under arbitrary avoided
witnesses disjoint from the two new ends. The existing locked pairs may
also form part of other witnesses. The bound does not divide by a history
probability, so it remains valid on impossible histories. -/
theorem protected_cylinder_count_step (owner : E → V) (W : Finset (E × E)) {x y : E}
    (xy : x≠y) (xf : x∉lockedEnds W) (yf : y∉lockedEnds W) (T : Finset (DefectIndex E))
    (out : ∀ j∈T,admissible owner j → x∉ends j ∧ y∉ends j) :
    let G := avoids (defect owner) T
    Fintype.card (pairingCylinder (insert (x,y) W)∩G : Set (Perfect E))*
      (Fintype.card E-(lockedEnds W).card-1)≤Fintype.card (pairingCylinder W∩G : Set (Perfect E)) := by
  intro G
  let A := {a : E // a≠x ∧ a∉lockedEnds W}
  let B := pairingCylinder (insert (x,y) W)
  let e := forceWithLockedPairs W x y xy xf yf
  let inj (z : ↥(B∩G) × A) : ↥(pairingCylinder W∩G) := by
    let zB : ↥B := ⟨z.1.val,z.1.property.1⟩
    let w := e.symm (zB,z.2)
    refine ⟨w.val,w.property,force_keeps_disjoint w.val T out ?_⟩
    have eq : (e w).1.val=zB.val := congrArg (fun q : ↥B × A => q.1.val) (e.apply_symm_apply (zB,z.2))
    change (e w).1.val∈G
    rw [eq]
    exact z.1.property.2
  have distinct : Function.Injective inj := by
    rintro ⟨a,i⟩ ⟨b,j⟩ h
    have eq := congrArg (fun t : ↥(pairingCylinder W∩G) => e ⟨t.val,t.property.1⟩) h
    have parts : a.val.val=b.val.val ∧ i.val=j.val := by simpa [inj,Subtype.ext_iff] using eq
    exact Prod.ext (Subtype.ext (Subtype.ext parts.1)) (Subtype.ext parts.2)
  have c := Fintype.card_le_of_injective inj distinct
  rw [Fintype.card_prod,show Fintype.card A=Fintype.card E-(lockedEnds W).card-1 from locked_free_partner_count W x xf] at c
  exact c

/-- Probability version with the exact denominator of the next prescribed
match, including nonuniform vertex degrees and any accumulated exclusion list. -/
theorem protected_cylinder_probability_step [Nonempty (Perfect E)] [MeasurableSpace (Perfect E)]
    [DiscreteMeasurableSpace (Perfect E)] (owner : E → V) (W : Finset (E × E)) {x y : E}
    (xy : x≠y) (xf : x∉lockedEnds W) (yf : y∉lockedEnds W) (T : Finset (DefectIndex E))
    (out : ∀ j∈T,admissible owner j → x∉ends j ∧ y∉ends j) :
    let G := avoids (defect owner) T
    let P := (PMF.uniformOfFintype (Perfect E)).toMeasure
    P.real (pairingCylinder (insert (x,y) W)∩G)*
      (Fintype.card E-(lockedEnds W).card-1 : ℕ)≤P.real (pairingCylinder W∩G) := by
  intro G P
  have raw := protected_cylinder_count_step owner W xy xf yf T out
  have mass (S : Set (Perfect E)) : P.real S=(Fintype.card S:ℝ)/Fintype.card (Perfect E) := by
    rw [measureReal_def,PMF.toMeasure_uniformOfFintype_apply S MeasurableSet.of_discrete,ENNReal.toReal_div]; simp
  rw [mass,mass,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  dsimp only at raw
  simp only [←Nat.card_eq_fintype_card] at raw ⊢
  exact_mod_cast raw
end GTAll.Enumeration
