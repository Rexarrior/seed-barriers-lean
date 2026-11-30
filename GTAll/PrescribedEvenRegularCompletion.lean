import GTAll.PrescribedGaussianDegreeList
import Mathlib.Algebra.Group.Fin.Basic
namespace GTAll.Prescribed
open Set

/-- At any population size n > 2m, the list with every degree equal to
2m is realized by a labelled graph. The two directions of each offset on
the cyclic group are distinct, including the endpoints m=0 and n=2m+1. -/
theorem even_regular_list_graphical {n m : ℕ} (room : 2*m<n) :
    listGraphical (fun _ : Fin n => 2*m) := by
  classical
  haveI : NeZero n := ⟨by omega⟩
  let step (i : Fin m) : Fin n := ⟨i.val+1,by omega⟩
  let delta : Fin m ⊕ Fin m → Fin n := Sum.elim step (fun i => -step i)
  have negVal (i : Fin m) : (-step i).val=n-(i.val+1) := by
    rw [Fin.coe_neg,Nat.mod_eq_of_lt (by change n-(i.val+1)<n; omega)]
  have stepInj : Function.Injective step := by
    intro i j eq
    have same := congrArg Fin.val eq
    exact Fin.ext (Nat.add_right_cancel same)
  have disjoint (i j : Fin m) : step i ≠ -step j := by
    intro eq
    have same := congrArg Fin.val eq
    rw [negVal] at same
    change i.val+1=n-(j.val+1) at same
    omega
  have injective : Function.Injective delta := by
    intro i j eq
    cases i with
    | inl i =>
      cases j with
      | inl j => exact congrArg Sum.inl (stepInj eq)
      | inr j => exact (disjoint i j eq).elim
    | inr i =>
      cases j with
      | inl j => exact (disjoint j i eq.symm).elim
      | inr j => exact congrArg Sum.inr (stepInj (neg_inj.mp eq))
  have nz (i) : delta i≠0 := by
    have non (j : Fin m) : step j≠0 := by
      intro e
      have wrong : j.val+1=0 := congrArg Fin.val e
      omega
    cases i with
    | inl j => exact non j
    | inr j => exact neg_ne_zero.mpr (non j)
  let G : SimpleGraph (Fin n) := {
    Adj := fun x y => ∃ i,y=x+delta i
    symm := by
      rintro x y ⟨i,rfl⟩
      cases i with
      | inl j => exact ⟨.inr j,by dsimp only [delta,Sum.elim_inl,Sum.elim_inr]; abel⟩
      | inr j => exact ⟨.inl j,by dsimp only [delta,Sum.elim_inl,Sum.elim_inr]; abel⟩
    loopless := by
      rintro x ⟨i,eq⟩
      exact nz i (add_left_cancel (show x+delta i=x+0 by rw [←eq,add_zero])) }
  refine ⟨G,?_⟩
  intro x
  let f (i : Fin m ⊕ Fin m) : G.neighborSet x := ⟨x+delta i,i,rfl⟩
  have fi : Function.Injective f := fun i j h => injective (add_left_cancel (congrArg Subtype.val h))
  have onto : Function.Surjective f := by
    rintro ⟨y,⟨i,rfl⟩⟩
    exact ⟨i,rfl⟩
  have size := Nat.card_congr (Equiv.ofBijective f ⟨fi,onto⟩)
  have sizeFin : Nat.card (Fin m)=m := by rw [Nat.card_eq_fintype_card,Fintype.card_fin]
  simpa only [Nat.card_sum,sizeFin,two_mul] using size.symm
end GTAll.Prescribed
