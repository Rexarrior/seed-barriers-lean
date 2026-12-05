import GTAll.DeadlineScientificAddresses

namespace GTAll.Service
open Finset GTAll.Quenched
open Classical
variable {I V : Type*}

/-- Completing a partial directed scientific read with a disjoint private copy
of each cell gives an injection into unordered original edges and private bits
when the scientific reads have strictly increasing actual transmission ranks. -/
noncomputable def packedQuery (q : I → Option (V × V)) (i : I) : Sym2 V ⊕ I :=
  match q i with
  | none => .inr i
  | some (u,v) => .inl s(u,v)

theorem directed_query_injection (q : I → Option (V × V)) (rank : V → ℕ)
    (unique : ∀ i j u v,q i=some (u,v) → q j=some (u,v) → i=j)
    (forward : ∀ i u v,q i=some (u,v) → rank u<rank v) : Function.Injective (packedQuery q) := by
  intro i j eq
  cases a : q i with
  | none =>
    cases b : q j with
    | none => simpa [packedQuery,a,b] using eq
    | some x => rcases x with ⟨u,v⟩; simp [packedQuery,a,b] at eq
  | some x =>
    obtain ⟨u,v⟩ := x
    cases b : q j with
    | none => simp [packedQuery,a,b] at eq
    | some y =>
      obtain ⟨s,t⟩ := y
      have pair : s(u,v)=s(s,t) := Sum.inl.inj (by simpa only [packedQuery,a,b] using eq)
      rcases Sym2.eq_iff.mp pair with same|rev
      · obtain ⟨rfl,rfl⟩ := same
        exact unique i j u v a b
      · have ab := forward i u v a
        have ba := forward j s t b
        rw [rev.1,rev.2] at ab
        omega

end GTAll.Service
