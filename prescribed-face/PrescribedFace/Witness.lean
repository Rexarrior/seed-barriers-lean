import PrescribedFace.Slab
import PrescribedFace.ThreeBases
import PrescribedFace.ThreePatches
open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube
namespace Hypercube.PrescribedFace
open Extension

def Weight {k} (z : Vertex k) := (Finset.univ.filter fun i => z i = true).card
def Witness (n k cost : ℕ) (allow : Vertex k → Prop) : Prop :=
  ∃ S : Finset (Vertex n × Vertex k), ProductWorks 3 n k S ∧ S.card ≤ cost ∧ ∀ p ∈ S, allow p.2

theorem Witness.upper {n k c allow} (w : Witness n k c allow) : H 3 n k ≤ c := by
  obtain ⟨_,hf,hc,_⟩ := w
  exact (product_upper hf).trans hc

theorem Witness.weaken {n k c allow} (w : Witness n k c allow) : Witness n k c (fun _ => True) := by
  obtain ⟨S,hf,hc,_⟩ := w
  exact ⟨S,hf,hc,by simp⟩

theorem witness_base {n k} {p : List ℕ} (h : Works 3 n k (paidSet n k p))
    {allow : Vertex k → Prop} (ok : ∀ x ∈ p, allow (layer n k (Hypercube.bits (n+k) x))) :
    Witness n k p.length allow := by
  classical
  let e := (join n k).symm
  let S := (paidSet n k p).map e.toEmbedding
  refine ⟨S,?_,?_,?_⟩
  · apply map_fills e _ _ (fills_iff_percolates.mpr h.2)
    · intro v w hv; apply join_edge.mpr; simpa [e] using hv
    · intro v hv
      rcases hv with hf|hp
      · exact Or.inl (face_iff_layer.mp hf)
      · exact Or.inr (Finset.mem_map.mpr ⟨v,hp,rfl⟩)
  · rw [Finset.card_map]; exact Finset.card_image_le.trans (List.toFinset_card_le p)
  · intro u hu
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
    exact ok _ (List.mem_toFinset.mp hx)

def Patch (h k cost : ℕ) (allow : Vertex k → Prop) : Prop :=
  ∃ T : Finset (Vertex h × Vertex k), T.card ≤ cost ∧ (∀ p ∈ T, allow p.2) ∧
  Fills 3 (prodAdj h k) (fun u => u.1 = zeroV h ∨ u.2 = zeroV k ∨ u ∈ T)

theorem Witness.step {n h k a b allow} (old : Witness n k a allow) (patch : Patch h k b allow) :
    Witness (n+h) k (a+b) allow := by
  obtain ⟨S,ho,hc,hs⟩ := old
  obtain ⟨T,ht,hq,hp⟩ := patch
  refine ⟨slabPaid S T,slab_step ho hp,(slab_card _ _).trans (Nat.add_le_add hc ht),?_⟩
  intro u hu
  rcases Finset.mem_union.mp hu with hm|hm
  · obtain ⟨p,h,rfl⟩ := Finset.mem_image.mp hm; exact hs p h
  · obtain ⟨p,h,rfl⟩ := Finset.mem_image.mp hm; exact hq p h

theorem patch_base {k h : ℕ} {paid : List ℕ}
    (hp : Percolates (hypercube (k+h)) 3 {v | ∃ x < 2^(k+h), Hypercube.bits (k+h) x = v ∧
       ((decide (x < 2^k ∨ x % 2^k = 0)) || paid.contains x) = true})
    {allow : Vertex k → Prop} (ok : ∀ x ∈ paid, allow (Hypercube.bits k x)) : Patch h k paid.length allow := by
  classical
  let e := (join k h).symm.trans (Equiv.prodComm _ _)
  let T := (paidSet k h paid).map e.toEmbedding
  refine ⟨T,?_,?_,?_⟩
  · rw [Finset.card_map]; exact Finset.card_image_le.trans (List.toFinset_card_le paid)
  · intro u hu
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
    exact ok _ (List.mem_toFinset.mp hx)
  · apply map_fills e _ _ (fills_iff_percolates.mpr hp)
    · intro v w hv
      have hh : prodAdj k h ((join k h).symm v) ((join k h).symm w) := join_edge.mpr (by simpa using hv)
      exact hh.elim (fun h => Or.inr ⟨h.2,h.1⟩) (fun h => Or.inl ⟨h.2,h.1⟩)
    · rintro _ ⟨x,hx,rfl,hs⟩
      simp only [Bool.or_eq_true,decide_eq_true_eq,List.contains_iff_mem] at hs
      rcases hs with (hf|hz)|hs
      · exact Or.inl (face_iff_layer.mp ((mem_face_iff hx).2 hf))
      · apply Or.inr (Or.inl ?_)
        change Hypercube.bits k x = _
        funext i
        have hh := congrArg (fun j : ℕ => j.testBit i.val) hz
        simpa [Hypercube.bits,Nat.testBit_mod_two_pow,i.isLt] using hh
      · exact Or.inr (Or.inr (Finset.mem_map.mpr ⟨_,Finset.mem_image.mpr ⟨x,List.mem_toFinset.mpr hs,rfl⟩,rfl⟩))
end Hypercube.PrescribedFace
