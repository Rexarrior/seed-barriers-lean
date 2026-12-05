import GTAll.ServiceCoordinates
import GTAll.MarkPolicy

namespace GTAll.Quenched
open Finset
variable {V : Type*} [DecidableEq V]

/-- The same ordered pair of labels has at most one scientific output cell.
    U targets are ordinary. J targets are outside the ordinary subgraph. -/
abbrev MixedCell (L : Finset V) :=
  ({u // u∈L} × {v // v∉L}) ⊕ (V × {v // v∈L})

def endpoints (L : Finset V) : MixedCell L → V × V
  | .inl (u,v) => (u.val,v.val)
  | .inr (u,v) => (u,v.val)

omit [DecidableEq V] in
theorem endpoints_injective (L : Finset V) : Function.Injective (endpoints L) := by
  rintro (⟨u,v⟩|⟨u,v⟩) (⟨x,y⟩|⟨x,y⟩) same
  · obtain ⟨a,b⟩ := Prod.mk.inj same
    exact congrArg Sum.inl (Prod.ext (Subtype.ext a) (Subtype.ext b))
  · have eq : v.val=y.val := congrArg Prod.snd same
    exact (v.property (eq.symm ▸ y.property)).elim
  · have eq : v.val=y.val := congrArg Prod.snd same
    exact (y.property (eq ▸ v.property)).elim
  · obtain ⟨a,b⟩ := Prod.mk.inj same
    exact congrArg Sum.inr (Prod.ext a (Subtype.ext b))

/-- Optional genuine address for an actually relevant transmission. The
    target's later physical rank excludes every possible reverse read;
    suppressed and poststop output cells retain their private addresses. -/
def mixedAddress (L : Finset V) (rank : V → ℕ) (needed : MixedCell L → Bool)
    (c : MixedCell L) : Sym2 V ⊕ MixedCell L :=
  let e := endpoints L c
  if needed c=true ∧ rank e.1<rank e.2 then Sum.inl s(e.1,e.2) else Sum.inr c

omit [DecidableEq V] in
theorem mixed_address_fresh (L : Finset V) (rank : V → ℕ) (needed : MixedCell L → Bool) :
    Function.Injective (mixedAddress L rank needed) := by
  intro i j h
  unfold mixedAddress at h
  dsimp only at h
  split at h <;> split at h
  · rename_i a b
    rcases Sym2.eq_iff.mp (Sum.inl.inj h) with same | rev
    · exact endpoints_injective L (Prod.ext same.1 same.2)
    · have hi := a.2
      have hj := b.2
      rw [rev.1,rev.2] at hi
      exact (lt_asymm hi hj).elim
  · contradiction
  · contradiction
  · exact Sum.inr.inj h

end GTAll.Quenched
