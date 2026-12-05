import GTAll.ForceMatching

namespace GTAll.Enumeration
open Finset GTAll.Pairing
set_option autoImplicit false

variable {E : Type*} [Fintype E] [DecidableEq E]

omit [DecidableEq E] in
private theorem no_partner {x u v : E} (f : Perfect E) (uv : f.val u=v) (xu : x≠u) (xv : x≠v) :
    f.val x≠u ∧ f.val x≠v := by
  have invert := f.property.reverse x (mem_univ _)
  have vu : f.val v=u := uv ▸ f.property.reverse u (mem_univ _)
  constructor
  · intro eq; rw [eq,uv] at invert; exact xv invert.symm
  · intro eq; rw [eq,vu] at invert; exact xu invert.symm

/-- Force a second specified pair inside the first-pair fibre. Exactly the
    two protected ends and the current end are unavailable as old partners. -/
def forceProtected (u v x y : E) (xy : x≠y)
    (ux : u≠x) (uy : u≠y) (vx : v≠x) (vy : v≠y) :
    {f : Perfect E // f.val u=v} ≃
      {g : Perfect E // g.val u=v ∧ g.val x=y} × {a : E // a≠x ∧ a≠u ∧ a≠v} where
  toFun f := (⟨force x y f.val,force_preserves f.val f.property ux uy vx vy,force_sets xy _⟩,
    ⟨f.val.val x,f.val.property.moves _ (mem_univ _),no_partner _ f.property ux.symm vx.symm⟩)
  invFun := fun ⟨g,a⟩ => ⟨relabel (Equiv.swap a.val y) g.val,by
    change Equiv.swap a.val y (g.val.val ((Equiv.swap a.val y).symm u))=v
    simp [Equiv.swap_apply_of_ne_of_ne a.property.2.1.symm uy,
      Equiv.swap_apply_of_ne_of_ne a.property.2.2.symm vy,g.property.1]⟩
  left_inv f := Subtype.ext (relabel_involution _ _ _)
  right_inv := by
    rintro ⟨g,a⟩
    have partner : (relabel (Equiv.swap a.val y) g.val).val x=a.val := by
      simp [relabel,Equiv.swap_apply_of_ne_of_ne a.property.1.symm xy,g.property.2]
    apply Prod.ext
    · apply Subtype.ext
      change force x y (relabel (Equiv.swap a.val y) g.val)=g.val
      unfold force; rw [partner]; exact relabel_involution _ _ _
    · exact Subtype.ext partner

/-- Specific matching-edge constraints outside the two forced endpoints
    survive. This is the deterministic implication needed for lopsided
    conditioning, uniformly over any family of preexisting obstructions. -/
theorem force_avoiding {x y : E} {ι : Type*} (f : Perfect E) (T : Finset ι)
    (pairs : ι → Finset (E × E))
    (free : ∀ j∈T,∀ uv∈pairs j,uv.1≠x ∧ uv.1≠y ∧ uv.2≠x ∧ uv.2≠y)
    (ok : ∀ j∈T,¬∀ uv∈pairs j,(force x y f).val uv.1=uv.2) :
    ∀ j∈T,¬∀ uv∈pairs j,f.val uv.1=uv.2 := by
  intro j hj h
  apply ok j hj
  intro uv huv
  obtain ⟨a,b,c,d⟩ := free j hj uv huv
  exact force_preserves f (h uv huv) a b c d

end GTAll.Enumeration
