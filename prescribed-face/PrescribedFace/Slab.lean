import PrescribedFace.Product
import Hypercube.Fibres
namespace Hypercube.PrescribedFace
open Extension

theorem cube_one (n : ℕ) : Fills 1 (cubeAdj n) (· = zeroV n) := by
  intro P hc hs
  apply Fibres.cube_induction P _ (hs _ rfl)
  intro u v hv hu
  exact hc v [u] (by simp) (by simp) (by simpa using And.intro hv hu)

private theorem axes_two (h k : ℕ) : Fills 2 (prodAdj h k)
    (fun p => p.1 = zeroV h ∨ p.2 = zeroV k) := by
  intro P hc hs
  suffices hh : ∀ y z, P (y,z) from fun p => hh p.1 p.2
  apply Fibres.cube_induction (fun y => ∀ z, P (y,z)) (zeroV h) (fun z => hs _ (Or.inl rfl))
  intro i y adj full
  have ne : i ≠ y := adj.ne.symm
  apply cube_one k _ (lower hc y [i] (by simp) (by simp) (by simpa using And.intro ne (And.intro adj full)))
  rintro z rfl
  exact hs _ (Or.inr rfl)

theorem slab_fills {S : Vertex n × Vertex k → Prop} {T : Vertex h × Vertex k → Prop}
    (old : Fills 3 (prodAdj n k) (fun p => p.2 = zeroV k ∨ S p))
    (patch : Fills 3 (prodAdj h k) (fun p => p.1 = zeroV h ∨ p.2 = zeroV k ∨ T p)) :
    Fills 3 (Box (cubeAdj n) (prodAdj h k))
      (fun p => p.2.2 = zeroV k ∨ (p.2.1 = zeroV h ∧ S (p.1,p.2.2)) ∨
        (p.1 = zeroV n ∧ T p.2)) := by
  intro P hc hs
  have atZero : ∀ x z, P (x,zeroV h,z) := by
    let f : Vertex n × Vertex k → Vertex n × Vertex h × Vertex k := fun p => (p.1,zeroV h,p.2)
    have inj : Function.Injective f := by rintro ⟨x,z⟩ ⟨x',z'⟩ e; simpa [f] using e
    have hc' : Closed 3 (prodAdj n k) (fun p => P (f p)) := by
      apply closed_map hc f inj
      rintro ⟨x,z⟩ ⟨x',z'⟩ (⟨ha,rfl⟩|⟨rfl,ha⟩)
      · exact Or.inl ⟨ha,rfl⟩
      · exact Or.inr ⟨rfl,Or.inr ⟨rfl,ha⟩⟩
    exact fun x z => old _ hc' (fun p hp => hs _ (hp.imp_right fun h => Or.inl ⟨rfl,h⟩)) (x,z)
  have axes (x : Vertex n) : ∀ p : Vertex h × Vertex k, p.1 = zeroV h ∨ p.2 = zeroV k → P (x,p) := by
    rintro ⟨y,z⟩ (rfl|rfl)
    · exact atZero x z
    · exact hs _ (Or.inl rfl)
  have start : ∀ p, P (zeroV n,p) := by
    apply patch _ (lower hc (zeroV n) [] (by simp) (by simp) (by simp))
    rintro p (hz|hz|ht)
    · exact axes _ p (Or.inl hz)
    · exact axes _ p (Or.inr hz)
    · exact hs _ (Or.inr (Or.inr ⟨rfl,ht⟩))
  suffices ho : ∀ x p, P (x,p) from fun p => ho p.1 p.2
  apply Fibres.cube_induction (fun x => ∀ p, P (x,p)) (zeroV n) start
  intro i x adj full
  apply axes_two h k _ (lower hc x [i] (by simp) (by simp) ?_) (axes x)
  simpa using And.intro adj.ne.symm (And.intro adj full)

noncomputable def flatten (n h k : ℕ) : Vertex n × Vertex h × Vertex k ≃ Vertex (n+h) × Vertex k :=
  (Equiv.prodAssoc _ _ _).symm.trans ((join n h).prodCongr (Equiv.refl _))

theorem flatten_edge {p q : Vertex n × Vertex h × Vertex k}
    (e : Box (cubeAdj n) (prodAdj h k) p q) :
    prodAdj (n+h) k (flatten n h k p) (flatten n h k q) := by
  rcases p with ⟨x,y,z⟩
  rcases q with ⟨x',y',z'⟩
  rcases e with ⟨ha,e⟩|⟨rfl,⟨ha,rfl⟩|⟨rfl,ha⟩⟩
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact Or.inl ⟨Fibres.appendAcross _ ha,rfl⟩
  · exact Or.inl ⟨Fibres.appendWithin _ ha,rfl⟩
  · exact Or.inr ⟨rfl,ha⟩

def slabPaid (S : Finset (Vertex n × Vertex k)) (T : Finset (Vertex h × Vertex k)) :
    Finset (Vertex (n+h) × Vertex k) :=
  S.image (fun p => (Fin.append p.1 (zeroV h),p.2)) ∪
  T.image (fun p => (Fin.append (zeroV n) p.1,p.2))

theorem slab_step {S : Finset (Vertex n × Vertex k)} {T : Finset (Vertex h × Vertex k)}
    (old : ProductWorks 3 n k S)
    (patch : Fills 3 (prodAdj h k) (fun p => p.1 = zeroV h ∨ p.2 = zeroV k ∨ p ∈ T)) :
    ProductWorks 3 (n+h) k (slabPaid S T) := by
  apply map_fills (flatten n h k) (fun _ _ => flatten_edge) _ (slab_fills old patch)
  rintro ⟨x,y,z⟩ (hf|⟨rfl,hs⟩|⟨rfl,ht⟩)
  · exact Or.inl hf
  · exact Or.inr (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(x,z),hs,rfl⟩))
  · exact Or.inr (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(y,z),ht,rfl⟩))

theorem slab_card (S : Finset (Vertex n × Vertex k)) (T : Finset (Vertex h × Vertex k)) :
    (slabPaid S T).card ≤ S.card + T.card :=
  (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)

end Hypercube.PrescribedFace
