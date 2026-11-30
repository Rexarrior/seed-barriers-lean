import GTAll.PrescribedEvenRegularCompletion

namespace GTAll.Prescribed

/-- Realize two arbitrary graphical populations as a single prescribed
degree list via the given labelling. In particular, independent even
regular classes can give nonzero prescribed degree variance. -/
theorem two_graphical_populations {n a b : ℕ} (e : Fin n ≃ (Fin a ⊕ Fin b))
    (u : Fin a → ℕ) (v : Fin b → ℕ) (gu : listGraphical u) (gv : listGraphical v) :
    listGraphical (fun i => Sum.elim u v (e i)) := by
  obtain ⟨G,valid⟩ := gu
  obtain ⟨H,fits⟩ := gv
  let T : SimpleGraph (Fin a ⊕ Fin b) := {
    Adj := fun i j => match i,j with
      | .inl x,.inl y => G.Adj x y
      | .inr x,.inr y => H.Adj x y
      | _,_ => False
    symm := by
      rintro (x|x) (y|y) h
      · exact G.adj_symm h
      · exact h.elim
      · exact h.elim
      · exact H.adj_symm h
    loopless := by rintro (x|x); exacts [G.loopless x,H.loopless x] }
  have left (x : Fin a) : Nat.card (T.neighborSet (.inl x))=u x := by
    let f (y : G.neighborSet x) : T.neighborSet (.inl x) := ⟨.inl y.val,y.property⟩
    have inj : Function.Injective f := fun _ _ h => Subtype.ext (Sum.inl.inj (congrArg Subtype.val h))
    have onto : Function.Surjective f := by
      rintro ⟨y,hy⟩
      cases y with
      | inl z => exact ⟨⟨z,hy⟩,rfl⟩
      | inr z => exact False.elim hy
    exact (Nat.card_congr (Equiv.ofBijective f ⟨inj,onto⟩)).symm.trans (valid x)
  have right (x : Fin b) : Nat.card (T.neighborSet (.inr x))=v x := by
    let f (y : H.neighborSet x) : T.neighborSet (.inr x) := ⟨.inr y.val,y.property⟩
    have inj : Function.Injective f := fun _ _ h => Subtype.ext (Sum.inr.inj (congrArg Subtype.val h))
    have onto : Function.Surjective f := by
      rintro ⟨y,hy⟩
      cases y with
      | inr z => exact ⟨⟨z,hy⟩,rfl⟩
      | inl z => exact False.elim hy
    exact (Nat.card_congr (Equiv.ofBijective f ⟨inj,onto⟩)).symm.trans (fits x)
  refine ⟨T.comap e,?_⟩
  intro i
  have h := Nat.card_congr ((SimpleGraph.Iso.comap e T).mapNeighborSet i)
  change Nat.card ((T.comap e).neighborSet i)=Nat.card (T.neighborSet (e i)) at h
  apply h.trans
  change Nat.card (T.neighborSet (e i))=Sum.elim u v (e i)
  cases e i with
  | inl x => exact left x
  | inr x => exact right x

theorem two_even_regular_classes {n a b m k : ℕ} (e : Fin n ≃ (Fin a ⊕ Fin b)) (am : 2*m<a) (bk : 2*k<b) :
    listGraphical (fun i => Sum.elim (fun _ => 2*m) (fun _ => 2*k) (e i)) :=
  two_graphical_populations e _ _ (even_regular_list_graphical am) (even_regular_list_graphical bk)
end GTAll.Prescribed
