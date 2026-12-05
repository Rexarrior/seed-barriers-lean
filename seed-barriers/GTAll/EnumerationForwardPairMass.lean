import GTAll.EnumerationDoubleEdgeMoment
namespace GTAll.Enumeration
open Finset

abbrev AscendingPair (A : Type*) [LinearOrder A] := (x : A) × {y : A // x<y}

private def readPair {A : Type*} [LinearOrder A] (p : Bool × AscendingPair A) : OrderedDistinct A :=
  if p.1 then ⟨p.2.2.val,p.2.1,p.2.2.property.ne⟩ else ⟨p.2.1,p.2.2.val,p.2.2.property.ne'⟩

private def sortPair {A : Type*} [LinearOrder A] (p : OrderedDistinct A) : Bool × AscendingPair A :=
  if h : p.1<p.2.val then (false,⟨p.1,p.2.val,h⟩)
  else (true,⟨p.2.val,p.1,lt_of_le_of_ne (le_of_not_gt h) p.2.property⟩)

def orientedPairEquiv (A : Type*) [LinearOrder A] : OrderedDistinct A ≃ Bool × AscendingPair A where
  toFun := sortPair
  invFun := readPair
  left_inv := by
    rintro ⟨x,y,ne⟩
    dsimp only [sortPair]
    split <;> rfl
  right_inv := by
    rintro ⟨b,x,y,h⟩
    cases b <;> simp [readPair,sortPair,h,lt_asymm h]

/-- Exactly half of ordered distinct stubs have increasing labels. -/
theorem double_card_ascending (A : Type*) [Fintype A] [LinearOrder A] :
    2*Fintype.card (AscendingPair A)=(Fintype.card A).descFactorial 2 := by
  have h := Fintype.card_congr (orientedPairEquiv A)
  simp only [Fintype.card_prod,Fintype.card_bool] at h
  rw [←h]
  simp [OrderedDistinct,Fintype.card_sigma,Fintype.card_subtype_compl,Nat.descFactorial_succ]
  ring

/-- Symmetric degree weights do not depend on the choice of the first
endpoint of a vertex pair. -/
theorem double_weight_ascending {A : Type*} [Fintype A] [LinearOrder A] (u : A → ℝ) :
    2*(∑ p : AscendingPair A,u p.1*u p.2.val)=∑ p : OrderedDistinct A,u p.1*u p.2.val := by
  let e := orientedPairEquiv A
  let g (p : OrderedDistinct A) := u p.1*u p.2.val
  have eq := (e.symm.sum_comp g)
  change (∑ p : Bool × AscendingPair A,g (readPair p))=∑ p : OrderedDistinct A,g p at eq
  rw [←eq,Fintype.sum_prod_type]
  simp [g,readPair,Fintype.sum_bool,mul_comm,two_mul]
end GTAll.Enumeration
