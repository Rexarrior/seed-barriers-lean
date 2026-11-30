import GTAll.EnumerationLockedCylinderPrice
namespace GTAll.Enumeration
open Finset MeasureTheory GTAll.Pairing
open scoped Classical
variable {E V : Type*} [Fintype E] [DecidableEq E]

def nonoverlappingPairs (W : Finset (E × E)) : Prop :=
  ∀ z∈W,z.1≠z.2 ∧ ∀ q∈W,q≠z → z.1≠q.1 ∧ z.1≠q.2 ∧ z.2≠q.1 ∧ z.2≠q.2

omit [Fintype E] in
theorem lockedEnds_card_le (W : Finset (E × E)) : (lockedEnds W).card≤2*W.card := by
  apply card_biUnion_le.trans
  calc (∑ z∈W,({z.1,z.2} : Finset E).card)≤∑ _z∈W,2 := sum_le_sum (fun _ _ => card_le_two)
       _ = _ := by simp [Nat.mul_comm]

/-- Coarse but uniform true conditional cylinder numerator for arbitrary
finitely many disjoint paired stub labels. The avoidance constraints may
be arbitrary as long as their incident endpoints avoid the requested ones. -/
theorem disjoint_history_short_cylinder [Nonempty (Perfect E)] [MeasurableSpace (Perfect E)]
    [DiscreteMeasurableSpace (Perfect E)] (owner : E → V) (T : Finset (DefectIndex E)) (W : Finset (E × E))
    (regular : nonoverlappingPairs W) (room : 4*W.card≤Fintype.card E)
    (away : ∀ z∈W,∀ j∈T,admissible owner j → z.1∉ends j ∧ z.2∉ends j) :
    let P := (PMF.uniformOfFintype (Perfect E)).toMeasure
    P.real (pairingCylinder W∩avoids (defect owner) T)≤
      (2/(Fintype.card E:ℝ))^W.card*P.real (avoids (defect owner) T) := by
  classical
  intro P
  induction W using Finset.induction_on with
  | empty => simp [pairingCylinder]
  | @insert z W absent ih =>
    have old : W⊆insert z W := subset_insert _ _
    have shape := regular z (mem_insert_self _ _)
    have valid : nonoverlappingPairs W := fun q h => ⟨(regular q (old h)).1,fun a h' ne => (regular q (old h)).2 a (old h') ne⟩
    rw [card_insert_of_not_mem absent] at room ⊢
    have size := lockedEnds_card_le W
    have spare : 0<Fintype.card E-(lockedEnds W).card-1 := by omega
    have left : z.1∉lockedEnds W ∧ z.2∉lockedEnds W := by
      constructor <;> intro h <;> obtain ⟨q,hq,hit⟩ := mem_biUnion.mp h
      · have a := shape.2 q (old hq) (fun eq => absent (eq ▸ hq))
        exact (mem_insert.mp hit).elim a.1 (fun h => a.2.1 (mem_singleton.mp h))
      · have a := shape.2 q (old hq) (fun eq => absent (eq ▸ hq))
        exact (mem_insert.mp hit).elim a.2.2.1 (fun h => a.2.2.2 (mem_singleton.mp h))
    have price := protected_cylinder_probability_step owner W shape.1 left.1 left.2 T (away z (mem_insert_self _ _))
    let G := avoids (defect owner) T
    let k := Fintype.card E-(lockedEnds W).card-1
    have kp : 0<(k:ℝ) := by exact_mod_cast spare
    have Lp : 0<(Fintype.card E:ℝ) := by exact_mod_cast (by omega : 0<Fintype.card E)
    have half : (Fintype.card E:ℝ)≤2*(k:ℝ) := by exact_mod_cast (by dsimp [k]; omega : Fintype.card E≤2*k)
    have exactCost : P.real (pairingCylinder (insert z W)∩G)≤P.real (pairingCylinder W∩G)/(k:ℝ) :=
      (le_div_iff₀ kp).mpr price
    have standard : 1/(k:ℝ)≤2/(Fintype.card E:ℝ) := by
      apply (div_le_div_iff₀ kp Lp).mpr; simpa only [one_mul] using half
    have prior := ih valid (by omega) (fun q h => away q (old h))
    calc _ ≤ _ := exactCost
         _ = P.real (pairingCylinder W∩G) * (1/(k:ℝ)) := by ring
         _ ≤ _ := mul_le_mul prior standard (by positivity) (by positivity)
         _ = (2/(Fintype.card E:ℝ))^(W.card+1)*P.real G := by rw [pow_succ]; ring
end GTAll.Enumeration
