import GTAll.EnumerationOriginalSimplicityTheorem
namespace GTAll.Enumeration
open Finset GTAll.Pairing GTAll.GraphPorts
open scoped Classical

/-- Remove any exposed collection of distinct pairs from an original
matching. The new labels enumerate exactly the untouched ends, even for
adaptive choices of the exposed pairs. All original vertices remain. -/
theorem remaining_ends_after_exposed_pairs (D : PairingInstance)
    (f : Perfect (Fin (2*D.pairs))) (X : Finset (Fin (2*D.pairs))) (once : Disjoint X (X.image f.val)) :
    let R := (X ∪ X.image f.val)ᶜ
    ∃ (e : Fin (2*(D.pairs-X.card)) ≃ ↥R),
      let D' : PairingInstance := ⟨D.vertices,D.pairs-X.card,fun j => D.owner (e j).val⟩
      D'.total=D.total-2*X.card ∧ D'.maximum≤D.maximum ∧
        ∀ v,D'.degree v≤D.degree v := by
  classical
  intro R
  have invol : Function.Involutive f.val := fun i => f.property.reverse _ (mem_univ i)
  have used : (X ∪ X.image f.val).card=2*X.card := by
    rw [card_union_of_disjoint once,card_image_of_injective _ invol.injective]
    omega
  have short := card_le_univ (X ∪ X.image f.val)
  rw [used,Fintype.card_fin] at short
  have cap : X.card≤D.pairs := by omega
  have card : Fintype.card ↥R=2*(D.pairs-X.card) := by
    rw [Fintype.card_coe,show R=(X∪X.image f.val)ᶜ from rfl,card_compl,used,Fintype.card_fin]
    omega
  let e := (Fintype.equivFinOfCardEq card).symm
  refine ⟨e,?_⟩
  intro D'
  have degrees (v : Fin D.vertices) : D'.degree v≤D.degree v := by
    let j (h : Port D'.owner v) : Port D.owner v := ⟨(e h.val).val,h.property⟩
    apply Fintype.card_le_of_injective j
    intro a b eq
    have raw := congrArg (fun u : Port D.owner v => u.val) eq
    exact Subtype.ext (e.injective (Subtype.ext raw))
  refine ⟨?_,Finset.sup_le fun v _ => (degrees v).trans (le_sup (mem_univ v)),degrees⟩
  change 2*((D.pairs-X.card:ℕ):ℝ)=2*D.pairs-2*X.card
  rw [Nat.cast_sub cap]
  ring
end GTAll.Enumeration
