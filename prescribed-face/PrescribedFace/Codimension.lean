import PrescribedFace.Slab
namespace Hypercube.PrescribedFace
open Extension

theorem codimension_step (r n k h : ℕ) : H r n (k+h) ≤ H r n k + H r (n+k) h := by
  classical
  obtain ⟨S,old,cs⟩ := product_optimal r n k
  obtain ⟨T,outer,ct⟩ := product_optimal r (n+k) h
  let oldMap (u : Vertex n × Vertex k) := (u.1,Fin.append u.2 (zeroV h))
  let newMap (u : Vertex (n+k) × Vertex h) :=
    (((join n k).symm u.1).1,Fin.append ((join n k).symm u.1).2 u.2)
  let seeds := S.image oldMap ∪ T.image newMap
  have good : ProductWorks r n (k+h) seeds := by
    intro P hc hs
    have oldClosed : Closed r (prodAdj n k) (fun u => P (oldMap u)) := by
      apply closed_map hc oldMap
      · rintro ⟨x,z⟩ ⟨x',z'⟩ he
        have heq := Prod.mk.inj he
        exact Prod.ext heq.1 (Fibres.appendInj heq.2).1
      · rintro ⟨x,z⟩ ⟨x',z'⟩ (⟨he,rfl⟩|⟨rfl,he⟩)
        · exact Or.inl ⟨he,rfl⟩
        · exact Or.inr ⟨rfl,Fibres.appendAcross _ he⟩
    have oldFull (u : Vertex n × Vertex k) : P (oldMap u) := by
      apply old _ oldClosed _ u
      rintro ⟨x,z⟩ (rfl|hz)
      · apply hs _ (Or.inl ?_)
        funext i; exact Fin.addCases (fun j => by simp [oldMap,zeroV]) (fun j => by simp [oldMap,zeroV]) i
      · exact hs _ (Or.inr (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_,hz,rfl⟩)))
    let e : Vertex (n+k) × Vertex h ≃ Vertex n × Vertex (k+h) :=
      (((join n k).symm.prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)).trans
        ((Equiv.refl _).prodCongr (join k h))
    have closed : Closed r (prodAdj (n+k) h) (fun u => P (newMap u)) := by
      apply closed_map hc newMap e.injective
      rintro ⟨v,z⟩ ⟨v',z'⟩ (⟨ha,rfl⟩|⟨rfl,ha⟩)
      · have hb : prodAdj n k ((join n k).symm v) ((join n k).symm v') := join_edge.mpr (by simpa using ha)
        rcases hb with ⟨hx,hz⟩|⟨hx,hz⟩
        · exact Or.inl ⟨hx,congrArg (fun t => Fin.append t z) hz⟩
        · exact Or.inr ⟨hx,Fibres.appendAcross _ hz⟩
      · exact Or.inr ⟨rfl,Fibres.appendWithin _ ha⟩
    intro u
    obtain ⟨v,rfl⟩ := e.surjective u
    change P (newMap v)
    apply outer _ closed _ v
    rintro ⟨w,z⟩ (rfl|hm)
    · exact oldFull ((join n k).symm w)
    · exact hs _ (Or.inr (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,hm,rfl⟩)))
  exact (product_upper good).trans ((Finset.card_union_le _ _).trans
    ((Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans (by rw [cs,ct])))
end Hypercube.PrescribedFace
