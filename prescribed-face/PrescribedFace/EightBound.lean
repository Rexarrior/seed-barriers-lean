import PrescribedFace.Eight
import PrescribedFace.Slab
import Hypercube.MarkedTransport
namespace Hypercube.PrescribedFace
open Extension
open MarkedFamily (wordEquiv word_edge outer_edge)

noncomputable def encodePair (n : ℕ) : Vertex n × Vertex 3 ≃ Z × Vertex n :=
  (Equiv.prodComm _ _).trans ((wordEquiv 3).symm.prodCongr (Equiv.refl _))

private theorem encodePair_zero (p : Vertex n × Vertex 3) (hz : p.2 = zeroV 3) :
    (encodePair n p).1 = 0 := by
  apply (wordEquiv 3).injective
  change wordEquiv 3 ((wordEquiv 3).symm p.2) = wordEquiv 3 0
  simpa [hz] using (MarkedFamily.word_zero 3).symm

private theorem to_word_fills {S : Finset (Vertex n × Vertex 3)} (h : ProductWorks r n 3 S) :
    Fills r (Box gz (cubeAdj n)) (fun v => v.1 = 0 ∨ v ∈ S.map (encodePair n).toEmbedding) := by
  apply map_fills (encodePair n) _ _ h
  · intro p q e
    rcases e with ⟨hx,hz⟩|⟨hx,hz⟩
    · exact Or.inr ⟨congrArg (wordEquiv 3).symm hz,hx⟩
    · exact Or.inl ⟨outer_edge (by change cubeAdj 3 ((wordEquiv 3) ((wordEquiv 3).symm p.2)) ((wordEquiv 3) ((wordEquiv 3).symm q.2)); simpa using hz),hx⟩
  · intro p hp
    exact hp.elim (fun h => Or.inl (encodePair_zero p h))
      (fun h => Or.inr (Finset.mem_map.mpr ⟨p,h,rfl⟩))

noncomputable def encodeEight (n : ℕ) : Y × (Z × Vertex n) ≃ Vertex (n+8) × Vertex 3 where
  toFun p := (Fin.append p.2.2 (wordEquiv 8 p.1),wordEquiv 3 p.2.1)
  invFun u := ((wordEquiv 8).symm (((join n 8).symm u.1).2),(wordEquiv 3).symm u.2,((join n 8).symm u.1).1)
  left_inv := by rintro ⟨y,z,x⟩; simp [join,Fin.appendEquiv]
  right_inv := by
    rintro ⟨u,z⟩
    simp only [Equiv.apply_symm_apply,Prod.mk.injEq,and_true]
    exact (join n 8).apply_symm_apply u

private theorem encodeEight_edge (a b : Y × (Z × Vertex n)) (h : Box gy (Box gz (cubeAdj n)) a b) :
    prodAdj (n+8) 3 (encodeEight n a) (encodeEight n b) := by
  obtain ⟨y,z,x⟩ := a
  obtain ⟨y',z',x'⟩ := b
  rcases h with ⟨hy,e⟩|⟨rfl,⟨hz,rfl⟩|⟨rfl,hx⟩⟩
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact Or.inl ⟨Fibres.appendWithin _ (word_edge hy),rfl⟩
  · exact Or.inr ⟨rfl,word_edge hz⟩
  · exact Or.inl ⟨Fibres.appendAcross _ hx,rfl⟩

theorem eight_bound (n : ℕ) : H 4 (n+8) 3 ≤ H 4 n 3 + 6*H 3 n 3 + 21 := by
  classical
  obtain ⟨S,hs,cs⟩ := product_optimal 4 n 3
  obtain ⟨T,ht,ct⟩ := product_optimal 3 n 3
  let old := S.map (encodePair n).toEmbedding
  let inner := T.map (encodePair n).toEmbedding
  let o := zeroV n
  let a := old.image (fun v => ((0 : Y),v))
  let b := leaves.toFinset.product inner
  let c := patchFin.image (fun p => (p.2,p.1,o))
  let paid := (a ∪ b ∪ c).map (encodeEight n).toEmbedding
  have hf := Eight.extension (o := o) (cube_one n) (fun x => (OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube.hypercube n).loopless.irrefl x)
    (to_word_fills ht) (to_word_fills hs) concrete_patch
  have good : ProductWorks 4 (n+8) 3 paid := by
    apply map_fills (encodeEight n) encodeEight_edge _ hf
    rintro ⟨y,z,x⟩ (rfl|⟨rfl,ho⟩|⟨hl,hi⟩|⟨hp,rfl⟩)
    · exact Or.inl (MarkedFamily.word_zero 3)
    all_goals apply Or.inr (Finset.mem_map.mpr ⟨_,?_,rfl⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_,ho,rfl⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_product.mpr ⟨List.mem_toFinset.mpr hl,hi⟩))
    · have hpatch : ∀ p : Z × Y, patchSites p → p ∈ patchFin := by unfold patchSites; decide +kernel
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,hpatch _ hp,rfl⟩)
  have hc : c.card ≤ 21 := Finset.card_image_le.trans (by decide : patchFin.card ≤ 21)
  have hb : b.card = 6 * H 3 n 3 := by
    change (leaves.toFinset ×ˢ inner).card = _
    rw [Finset.card_product,show leaves.toFinset.card = 6 by decide]
    simp only [inner,Finset.card_map,ct]
  have ha : a.card ≤ H 4 n 3 := Finset.card_image_le.trans (by simp [old,cs])
  have hu := Finset.card_union_le a b
  have huv := Finset.card_union_le (a ∪ b) c
  apply (product_upper good).trans
  rw [Finset.card_map]
  omega
end Hypercube.PrescribedFace
