import GTAll.ForceTwo
import GTAll.ForcedMass
namespace GTAll.Enumeration
open Finset GTAll.Pairing MeasureTheory
variable {E : Type*} [Fintype E] [DecidableEq E]

def lockedEnds (W : Finset (E × E)) := W.biUnion (fun z => {z.1,z.2})
def pairingCylinder (W : Finset (E × E)) : Set (Perfect E) := {g | ∀ z∈W,g.val z.1=z.2}

omit [Fintype E] in
theorem locked_left {W : Finset (E × E)} {z : E × E} (h : z∈W) : z.1∈lockedEnds W :=
  mem_biUnion.mpr ⟨z,h,mem_insert_self _ _⟩
omit [Fintype E] in
theorem locked_right {W : Finset (E × E)} {z : E × E} (h : z∈W) : z.2∈lockedEnds W :=
  mem_biUnion.mpr ⟨z,h,mem_insert_of_mem (mem_singleton_self _)⟩

theorem locked_partner_outside (W : Finset (E × E)) (g : Perfect E) (ok : g∈pairingCylinder W)
    {x : E} (free : x∉lockedEnds W) : g.val x∉lockedEnds W := by
  intro h
  obtain ⟨⟨u,v⟩,inW,endpoint⟩ := mem_biUnion.mp h
  have uv : g.val u=v := ok (u,v) inW
  have vu : g.val v=u := uv ▸ g.property.reverse u (mem_univ _)
  have rev := g.property.reverse x (mem_univ _)
  rcases mem_insert.mp endpoint with left | right
  · rw [left,uv] at rev
    exact free (rev ▸ locked_right inW)
  · have eq : g.val x=v := mem_singleton.mp right
    rw [eq,vu] at rev
    exact free (rev ▸ locked_left inW)

/-- Exact switching bijection after an arbitrary fixed collection of matching
pairs has already been prescribed. It does not require the restriction to be
realizable, and counts all remaining choices for the exposed old partner. -/
def forceWithLockedPairs (W : Finset (E × E)) (x y : E) (xy : x≠y)
    (xf : x∉lockedEnds W) (yf : y∉lockedEnds W) :
    ↥(pairingCylinder W) ≃ ↥(pairingCylinder (insert (x,y) W)) × {a : E // a≠x ∧ a∉lockedEnds W} where
  toFun g := (⟨force x y g.val,by
    intro z hz
    rcases mem_insert.mp hz with rfl | old
    · exact force_sets xy _
    · have u := locked_left old
      have v := locked_right old
      exact force_preserves _ (g.property z old) (fun h => xf (h ▸ u)) (fun h => yf (h ▸ u))
        (fun h => xf (h ▸ v)) (fun h => yf (h ▸ v))⟩,
    ⟨g.val.val x,g.val.property.moves _ (mem_univ _),locked_partner_outside W g.val g.property xf⟩)
  invFun := fun ⟨g,a⟩ => ⟨relabel (Equiv.swap a.val y) g.val,by
    intro z old
    have u := locked_left old
    have v := locked_right old
    have locked := g.property z (mem_insert_of_mem old)
    change Equiv.swap a.val y (g.val.val ((Equiv.swap a.val y).symm z.1))=z.2
    simp [Equiv.swap_apply_of_ne_of_ne (show z.1≠a.val from fun h => a.property.2 (h ▸ u))
      (show z.1≠y from fun h => yf (h ▸ u)),Equiv.swap_apply_of_ne_of_ne
      (show z.2≠a.val from fun h => a.property.2 (h ▸ v)) (show z.2≠y from fun h => yf (h ▸ v)),locked]⟩
  left_inv g := Subtype.ext (relabel_involution _ _ _)
  right_inv := by
    rintro ⟨g,a⟩
    have pair := g.property (x,y) (mem_insert_self _ _)
    have partner : (relabel (Equiv.swap a.val y) g.val).val x=a.val := by
      change g.val.val x=y at pair
      simp [relabel,Equiv.swap_apply_of_ne_of_ne a.property.1.symm xy,pair]
    apply Prod.ext
    · apply Subtype.ext
      change force x y (relabel (Equiv.swap a.val y) g.val)=g.val
      unfold force; rw [partner]; exact relabel_involution _ _ _
    · exact Subtype.ext partner

open scoped Classical
/-- The denominator of the next forcing price is the exact number of
available old partners, irrespective of the other end labels. -/
theorem locked_free_partner_count (W : Finset (E × E)) (x : E) (free : x∉lockedEnds W) :
    Fintype.card {a : E // a≠x ∧ a∉lockedEnds W}=Fintype.card E-(lockedEnds W).card-1 := by
  have eq : {a : E // a≠x ∧ a∉lockedEnds W} ≃ {a : E // a∉insert x (lockedEnds W)} :=
    Equiv.subtypeEquivProp (by ext a; simp)
  rw [Fintype.card_congr eq,Fintype.card_subtype_compl,Fintype.card_coe,card_insert_of_not_mem free]
  omega
end GTAll.Enumeration
