import GTAll.EnumerationInput
import Mathlib.GroupTheory.Perm.Basic

namespace GTAll.Enumeration
open Finset GTAll.Pairing
set_option autoImplicit false

variable {E : Type*} [Fintype E] [DecidableEq E]

abbrev Perfect (E : Type*) [Fintype E] := {f : E → E // Mate univ f}

def relabel (π : Equiv.Perm E) (f : Perfect E) : Perfect E :=
  ⟨fun x => π (f.val (π.symm x)),fun _ _ => mem_univ _,by
    intro i _
    intro eq
    exact f.property.moves _ (mem_univ _) (π.injective (eq.trans (π.apply_symm_apply i).symm)),by
    intro i _
    simp [f.property.reverse _ (mem_univ _)]⟩

theorem relabel_involution (a b : E) (f : Perfect E) :
    relabel (Equiv.swap a b) (relabel (Equiv.swap a b) f)=f := by
  apply Subtype.ext; funext u
  simp [relabel]

def force (x y : E) (f : Perfect E) : Perfect E := relabel (Equiv.swap (f.val x) y) f

theorem force_sets {x y : E} (xy : x≠y) (f : Perfect E) : (force x y f).val x=y := by
  have fx : x≠f.val x := (f.property.moves x (mem_univ _)).symm
  simp [force,relabel,Equiv.swap_apply_of_ne_of_ne fx xy]

theorem force_preserves {x y u v : E} (f : Perfect E) (h : f.val u=v)
    (ux : u≠x) (uy : u≠y) (vx : v≠x) (vy : v≠y) : (force x y f).val u=v := by
  have vu : f.val v=u := h ▸ f.property.reverse u (mem_univ _)
  have ufx : u≠f.val x := by
    intro e; have q := congrArg f.val e
    rw [h,f.property.reverse _ (mem_univ _)] at q
    exact vx q
  have vfx : v≠f.val x := by
    intro e; have q := congrArg f.val e
    rw [vu,f.property.reverse _ (mem_univ _)] at q
    exact ux q
  simp [force,relabel,Equiv.swap_apply_of_ne_of_ne ufx uy,Equiv.swap_apply_of_ne_of_ne vfx vy,h]

/-- A perfect matching before forcing is uniquely recorded by its image and
    the original partner. The second coordinate ranges over all other ends. -/
def forceEquiv (x y : E) (xy : x≠y) :
    Perfect E ≃ {g : Perfect E // g.val x=y} × {a : E // a≠x} where
  toFun f := (⟨force x y f,force_sets xy f⟩,⟨f.val x,f.property.moves _ (mem_univ _)⟩)
  invFun t := relabel (Equiv.swap t.2.val y) t.1.val
  left_inv f := relabel_involution _ _ _
  right_inv := by
    rintro ⟨⟨g,edge⟩,⟨a,ax⟩⟩
    have partner : (relabel (Equiv.swap a y) g).val x=a := by
      simp [relabel,Equiv.swap_apply_of_ne_of_ne ax.symm xy,edge]
    apply Prod.ext
    · apply Subtype.ext
      change force x y (relabel (Equiv.swap a y) g)=g
      unfold force; rw [partner]; exact relabel_involution _ _ _
    · exact Subtype.ext partner

end GTAll.Enumeration
