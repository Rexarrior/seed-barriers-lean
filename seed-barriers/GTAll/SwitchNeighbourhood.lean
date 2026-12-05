import GTAll.ResidualSwitch
import GTAll.SimpleAssignment

namespace GTAll.Enumeration
open Finset GTAll.Clocks
open scoped Classical
set_option autoImplicit false
variable {E V : Type*} [Fintype E] [DecidableEq E] [DecidableEq V]

def ownerRow (owner : E → V) (v : V) := univ.filter (fun i => owner i=v)

def neighbours (owner : E → V) (f : Perfect E) (v : V) := (ownerRow owner v).image (fun i => owner (f.val i))

def nearEnds (owner : E → V) (f : Perfect E) (v : V) : Finset E :=
  (insert v (neighbours owner f v)).biUnion (ownerRow owner)

theorem near_card (owner : E → V) (f : Perfect E) (v : V) (D : ℕ) (cap : ∀ w,(ownerRow owner w).card≤D) :
    (nearEnds owner f v).card≤(D+1)*D := by
  have count : (insert v (neighbours owner f v)).card≤D+1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right ((card_image_le).trans (cap v)) 1)
  apply card_biUnion_le.trans
  apply (sum_le_sum (fun w _ => cap w)).trans
  simp only [sum_const,nsmul_eq_mul]
  exact Nat.mul_le_mul_right D count

theorem near_iff (owner : E → V) (f : Perfect E) (v : V) (y : E) :
    y∈nearEnds owner f v ↔ owner y=v ∨ ∃ e,owner e=v ∧ owner (f.val e)=owner y := by
  simp [nearEnds,ownerRow,neighbours]

def risky (owner : E → V) (f : Perfect E) (x : E) :=
  nearEnds owner f (owner x) ∪ (nearEnds owner f (owner (f.val x))).image f.val

theorem risky_count (owner : E → V) (f : Perfect E) (x : E) (D : ℕ) (cap : ∀ w,(ownerRow owner w).card≤D) :
    (risky owner f x).card≤2*((D+1)*D) := by
  dsimp only [risky]
  apply (card_union_le _ _).trans
  rw [two_mul]
  exact Nat.add_le_add (near_card owner f _ D cap) ((card_image_le).trans (near_card owner f _ D cap))

omit [DecidableEq V] in
/-- Replacing two disjoint allowed edges with the proposed cross edges
    preserves simplicity when the four vertex owners are distinct and the two
    proposed vertex pairs were previously absent. -/
theorem cross_simple (owner : E → V) (f g : Perfect E) (a b c d : E)
    (old : SimpleEnds owner f.val)
    (distinct : Function.Injective (![owner a,owner b,owner c,owner d] : Fin 4 → V))
    (left : ¬∃ e,owner e=owner a ∧ owner (f.val e)=owner c)
    (right : ¬∃ e,owner e=owner b ∧ owner (f.val e)=owner d)
    (ac : g.val a=c) (bd : g.val b=d)
    (preserve : ∀ e,e≠a → e≠b → e≠c → e≠d → g.val e=f.val e) : SimpleEnds owner g.val := by
  have ca : g.val c=a := ac ▸ g.property.reverse a (mem_univ _)
  have db : g.val d=b := bd ▸ g.property.reverse b (mem_univ _)
  have rev (i j : V) (h : ¬∃ e,owner e=i ∧ owner (f.val e)=j) : ¬∃ e,owner e=j ∧ owner (f.val e)=i := by
    rintro ⟨e,he,hf⟩
    exact h ⟨f.val e,hf,by simpa only [f.property.reverse e (mem_univ _)] using he⟩
  have inject (i j : Fin 4) (h : i≠j) : (![owner a,owner b,owner c,owner d] : Fin 4 → V) i≠
      (![owner a,owner b,owner c,owner d] : Fin 4 → V) j := fun eq => h (distinct eq)
  have diff : owner a≠owner b ∧ owner a≠owner c ∧ owner a≠owner d ∧ owner b≠owner c ∧ owner b≠owner d ∧ owner c≠owner d :=
    ⟨inject 0 1 (by decide),inject 0 2 (by decide),inject 0 3 (by decide),inject 1 2 (by decide),inject 1 3 (by decide),inject 2 3 (by decide)⟩
  rcases diff with ⟨ab,az,ad,bc,be,cd⟩
  have cases (e : E) : e=a ∨ e=b ∨ e=c ∨ e=d ∨ g.val e=f.val e := by
    by_cases ha : e=a; exact Or.inl ha
    by_cases hb : e=b; exact Or.inr (Or.inl hb)
    by_cases hc : e=c; exact Or.inr (Or.inr (Or.inl hc))
    by_cases hd : e=d; exact Or.inr (Or.inr (Or.inr (Or.inl hd)))
    exact Or.inr (Or.inr (Or.inr (Or.inr (preserve e ha hb hc hd))))
  refine ⟨?_,?_⟩
  · intro e; rcases cases e with rfl|rfl|rfl|rfl|h <;> simp_all only [ne_eq,not_false_eq_true] <;> first | exact old.noLoop _ | exact Ne.symm az | exact Ne.symm be
  · intro e t eq1 eq2
    rcases cases e with rfl|rfl|rfl|rfl|he <;> rcases cases t with rfl|rfl|rfl|rfl|ht
    all_goals first | rfl | exact (ab eq1).elim | exact (az eq1).elim | exact (ad eq1).elim |
      exact (bc eq1).elim | exact (be eq1).elim | exact (cd eq1).elim | exact (ab eq1.symm).elim |
      exact (az eq1.symm).elim | exact (ad eq1.symm).elim | exact (bc eq1.symm).elim | exact (be eq1.symm).elim | exact (cd eq1.symm).elim |
      exact old.noParallel eq1 (by simpa only [he,ht] using eq2) |
      exact (left ⟨_,eq1.symm,by simpa only [ht,ac] using eq2.symm⟩).elim |
      exact (right ⟨_,eq1.symm,by simpa only [ht,bd] using eq2.symm⟩).elim |
      exact (rev _ _ left ⟨_,eq1.symm,by simpa only [ht,ca] using eq2.symm⟩).elim |
      exact (rev _ _ right ⟨_,eq1.symm,by simpa only [ht,db] using eq2.symm⟩).elim |
      exact (left ⟨_,eq1,by simpa only [he,ac] using eq2⟩).elim |
      exact (right ⟨_,eq1,by simpa only [he,bd] using eq2⟩).elim |
      exact (rev _ _ left ⟨_,eq1,by simpa only [he,ca] using eq2⟩).elim |
      exact (rev _ _ right ⟨_,eq1,by simpa only [he,db] using eq2⟩).elim
end GTAll.Enumeration
