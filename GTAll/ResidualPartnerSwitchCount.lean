import GTAll.SwitchAccept
import GTAll.DegreeGraphs
namespace GTAll.Enumeration
open Finset GTAll.GraphPorts GTAll.Clocks
open Classical
variable {E V : Type*} [Fintype E] [DecidableEq E] [DecidableEq V]

/-- The proposed oriented edge is recovered as the new partner of x. With
the original partner b fixed, reversing the two-edge switching is unique. -/
theorem recover_forced_partner (x y : E) (xy : x≠y) (f : Perfect E) :
    force x (f.val x) (force x y f)=f := by
  change relabel (Equiv.swap ((force x y f).val x) (f.val x)) (relabel (Equiv.swap (f.val x) y) f)=f
  rw [force_sets xy,Equiv.swap_comm y (f.val x),relabel_involution]

/-- Count accepted oriented two-edge switchings out of a fixed port pair
across all simple completions of the residual degree list. -/
theorem residual_partner_switch_count (owner : E → V) (D : ℕ) (cap : ∀ v,(ownerRow owner v).card≤D) (x b : E) :
    Nat.card {g : SimpleFunctions owner // g.val x=b} * (Fintype.card E-2*((D+1)*D)) ≤
      Nat.card (SimpleFunctions owner) := by
  let H := SimpleFunctions owner
  let B := {g : H // g.val x=b}
  let m (g : B) : Perfect E := ⟨g.val.val,g.val.property.1⟩
  let good (g : B) := (risky owner (m g) x)ᶜ
  let enc (p : Σ g : B,↥(good g)) : H :=
    ⟨(force x p.2.val (m p.1)).val,(force x p.2.val (m p.1)).property,
      outside_accepts owner (m p.1) x p.2.val p.1.val.property.2 (mem_compl.mp p.2.property)⟩
  have diff (g : B) (y : ↥(good g)) : x≠y.val := by
    intro h;apply (mem_compl.mp y.property)
    exact mem_union_left _ ((near_iff ..).mpr (Or.inl (congrArg owner h.symm)))
  have old (g : B) (y : ↥(good g)) : force x b (force x y.val (m g))=m g := by
    rw [←g.property];exact recover_forced_partner x y.val (diff g y) (m g)
  have inject : Function.Injective enc := by
    rintro ⟨g,y⟩ ⟨g',y'⟩ eq
    have h : force x y.val (m g)=force x y'.val (m g') := Subtype.ext (congrArg (fun z : H => z.val) eq)
    have mg := (old g y).symm.trans ((congrArg (force x b) h).trans (old g' y'))
    have eg : g=g' := Subtype.ext (Subtype.ext (congrArg (fun z : Perfect E => z.val) mg))
    subst g'
    have ey := congrArg (fun t : Perfect E => t.val x) h
    have eqy : y.val=y'.val := (force_sets (diff g y) (m g)).symm.trans (ey.trans (force_sets (diff g y') (m g)))
    cases Subtype.ext eqy; rfl
  letI : Fintype H := Fintype.ofFinite _
  letI : Fintype B := Fintype.ofFinite _
  have count (g : B) : Fintype.card E-2*((D+1)*D)≤Fintype.card ↥(good g) := by
    rw [Fintype.card_coe,show good g=(risky owner (m g) x)ᶜ from rfl,card_compl]
    exact Nat.sub_le_sub_left (risky_count owner (m g) x D cap) _
  change Nat.card B*_≤Nat.card H
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  apply LE.le.trans _ (Fintype.card_le_of_injective enc inject)
  rw [Fintype.card_sigma]
  simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s:=univ) (fun (g : B) _ => count g)
end GTAll.Enumeration
