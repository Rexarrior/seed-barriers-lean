import GTAll.ForceTwo

namespace GTAll.Enumeration
open Finset
open scoped Classical
set_option autoImplicit false
variable {E : Type*} [Fintype E] [DecidableEq E]

private theorem force_back {x y : E} (xy : x≠y) (f : Perfect E) :
    force x (f.val x) (force x y f)=f := by
  change relabel (Equiv.swap ((force x y f).val x) (f.val x)) (relabel (Equiv.swap (f.val x) y) f)=f
  rw [force_sets xy,Equiv.swap_comm y (f.val x),relabel_involution]

/-- Reject a partner proposal when the forced matching leaves the allowed
    family. An accepted proposal replaces itself with the old partner; this
    is a measure-preserving involution on uniform pairs (completion,proposal). -/
noncomputable def rejectionEquiv (x : E) (H : Finset (Perfect E)) (S : Finset E)
    (notSelf : x∉S) (stays : ∀ f∈H,f.val x∈S) :
    (↥H × ↥S) ≃ (↥H × ↥S) := by
  classical
  let run (p : ↥H × ↥S) : ↥H × ↥S :=
    if h : force x p.2.val p.1.val∈H then
      (⟨force x p.2.val p.1.val,h⟩,⟨p.1.val.val x,stays _ p.1.property⟩) else p
  have invol : Function.Involutive run := by
    rintro ⟨⟨f,hf⟩,⟨y,hy⟩⟩
    have xy : x≠y := fun eq => notSelf (eq ▸ hy)
    by_cases accept : force x y f∈H
    · have back := force_back xy f
      simp [run,accept,back,force_sets xy,hf]
    · simp [run,accept]
  exact invol.toPerm run

end GTAll.Enumeration
