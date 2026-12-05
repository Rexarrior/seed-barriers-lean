import GTAll.QuenchedFrozenTerminalDisagreement
import GTAll.ReferenceGraphPassage
namespace GTAll.Service
open Finset Set MeasureTheory GTAll.Quenched GTAll.Marks GTAll.ERCenter GTAll.Revealment
open scoped Classical symmDiff
variable {n : ℕ}
local instance (priority := 2000) frozenPassageEq : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq
set_option maxHeartbeats 1200000

/-- At fixed original observation and seed set, terminal probability differs
from strict queue survival by at most the actual intermediate-closure
probability and an explicit O(d^5/n). The estimate is uniform over every
nonnegative duration vector and every (possibly deterministic) filler law. -/
theorem frozen_terminal_probability_vs_queue (r : Fin n → ℕ) (positive : ∀ v,0<r v)
    (H : SimpleGraph (Ordinary r)) (S : Finset (Fin n)) (delay : Fin n → ℝ) (delay0 : ∀ v,0≤delay v)
    (ord scan : Equiv.Perm (Fin n)) (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n))
    (target : ℕ) {d c L B : ℝ} (np : 0<(n:ℝ)) (dp : 0<d) (cp : 0<c) (lp : 0≤L) (p1 : d/n<1)
    (big : 8*c*(L+1)≤B) (deg : 8*B/c^2≤d) (size : 2≤B*n/d^4)
    (second : (n:ℝ)/(2*c)≤ordinaryPower H 2) (third : ordinaryPower H 3≤2*n*d^2/c^3)
    (room : ⌊B*n/d^4⌋₊≤n) (apart : ⌊B*n/d^4⌋₊+(Finset.univ.filter (fun v => r v=1)).card<target)
    (F : Measure (PhysicalCell (Fin n) ⌊B*n/d^4⌋₊ (Fintype.card (Fin n)) → Bool)) [IsProbabilityMeasure F] :
    let M := graphModel r H S delay (labelOrder scan) (graphWalk r H walk) n (n+1) none
    let s := initial (graphInitial r H S (labelOrder ord)) (∅ : Finset H.ConnectedComponent)
    let D := randomEdges M.slow
    let P := Measure.pi (fun _ : ↥D => coin (d/n) p1.le)
    let f := ⌊B*n/d^4⌋₊
    let m := ⌊L*n/d^3⌋₊
    let A (b : ↥D → Bool) := (closure (graphFromObservation r H b) r S).card
    let Q (z : (↥D → Bool) × (PhysicalCell (Fin n) f (Fintype.card (Fin n)) → Bool)) :=
      let word := earlyGraphWord r H S delay ord scan walk f (Sum.elim z.1 z.2)
      hybridQueue M.slow M.seed M.threshold (fun c => (members M c).card) s.seen (Fintype.card (Fin n)) f
        (wordColumns M word) (wordMarks word)
    |P.real {b | target≤A b}-(P.prod F).real {z | ∀ j≤f,0<Q z j}|≤
      P.real {b | m<A b ∧ A b<target}+(32*B/c^3)*d^5/n := by
  intro M s D P f m A Q
  let I := PhysicalCell (Fin n) f (Fintype.card (Fin n)) → Bool
  let goal := {b | target≤A b}
  let middle := {b | m<A b ∧ A b<target}
  let qs (b : ↥D → Bool) := bundles M ∅ ∅ (liftFree D b) f s
  let miss := {b | (qs b).length=f ∧ ((qs b).foldl (appendBundle M) s).history.length≤m}
  let live := {z | ∀ j≤f,0<Q z j}
  let full : Set I := Set.univ
  have rect (a : Set (↥D → Bool)) : (P.prod F).real (a ×ˢ full)=P.real a := by
    rw [measureReal_prod_prod,show F.real full=1 from measureReal_univ_eq_one,mul_one]
  have inc : (goal ×ˢ full) ∆ live ⊆ (middle ×ˢ full) ∪ (miss ×ˢ full) := by
    rintro ⟨b,y⟩ h
    have ne : ¬((∀ j≤f,0<Q (b,y) j) ↔ target≤A b) := by
      intro eq
      rcases Set.mem_symmDiff.mp h with ⟨yes,no⟩ | ⟨yes,no⟩
      · exact no (eq.mpr yes.1)
      · exact no ⟨eq.mp yes,trivial⟩
    rcases frozen_terminal_queue_disagreement r positive H S delay delay0 ord scan walk f m target room apart b y ne with mid | fail
    · exact Or.inl ⟨mid,trivial⟩
    · exact Or.inr ⟨fail,trivial⟩
  have price := original_outside_rank_shortfall r positive H S delay ord scan walk np dp cp lp p1 big deg size second third
  rw [←rect goal]
  apply (abs_measureReal_sub_le_measureReal_symmDiff MeasurableSet.of_discrete.nullMeasurableSet MeasurableSet.of_discrete.nullMeasurableSet).trans
  apply (measureReal_mono inc).trans
  apply (measureReal_union_le _ _).trans
  rw [rect,rect]
  exact add_le_add_left price _
end GTAll.Service
