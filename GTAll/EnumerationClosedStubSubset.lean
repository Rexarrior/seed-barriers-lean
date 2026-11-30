import GTAll.EnumerationPartialMatchingOdds
namespace GTAll.Enumeration
open Finset MeasureTheory GTAll.Pairing
open scoped Function Classical

/-- On the original matching, the exact mass for a designated even set of
stubs to have every partner within that set. This counts all internal
matchings at once, with no prescribed orientation. -/
theorem closed_stub_subset_mass {E : Type*} [Fintype E] [DecidableEq E] [Nonempty (Perfect E)]
    [MeasurableSpace (Perfect E)] [DiscreteMeasurableSpace (Perfect E)]
    (S : Finset E) (even : Even S.card) :
    let P := (PMF.uniformOfFintype (Perfect E)).toMeasure
    P.real {f : Perfect E | ∀ x∈S,f.val x∈S} =
      (Nat.doubleFactorial (S.card-1):ℝ)*Nat.doubleFactorial (Fintype.card E-S.card-1)/Nat.doubleFactorial (Fintype.card E-1) := by
  classical
  intro P
  let A (a : Perfect ↥S) := {f : Perfect E | ∀ x : ↥S,f.val x.val=(a.val x).val}
  have disj : Pairwise (Disjoint on A) := by
    intro a b ab
    apply Set.disjoint_left.mpr
    intro f fa fb
    exact ab (Subtype.ext (funext fun x => Subtype.ext ((fa x).symm.trans (fb x))))
  have union : {f : Perfect E | ∀ x∈S,f.val x∈S}=⋃ a,A a := by
    ext f
    constructor
    · intro inside
      let a : Perfect ↥S := ⟨fun x => ⟨f.val x.val,inside x.val x.property⟩,fun _ _ => mem_univ _,
        fun x _ eq => f.property.moves x.val (mem_univ _) (congrArg Subtype.val eq),
        fun x _ => Subtype.ext (f.property.reverse x.val (mem_univ _))⟩
      exact Set.mem_iUnion.mpr ⟨a,fun _ => rfl⟩
    · intro h x hx
      obtain ⟨a,hf⟩ := Set.mem_iUnion.mp h
      rw [hf ⟨x,hx⟩]
      exact (a.val ⟨x,hx⟩).property
  have atom (a : Perfect ↥S) : P.real (A a) =
      (Nat.doubleFactorial (Fintype.card E-S.card-1):ℝ)/Nat.doubleFactorial (Fintype.card E-1) :=
    exact_partial_matching_odds S a
  have sz : Fintype.card (Perfect ↥S)=Nat.doubleFactorial (S.card-1) := by
    simpa only [Fintype.card_coe] using
      (perfect_even_cardinality (E:=↥S) (by simpa only [Fintype.card_coe] using even))
  rw [union,measureReal_iUnion_fintype disj (fun _ => MeasurableSet.of_discrete)]
  simp only [atom,sum_const,card_univ,nsmul_eq_mul,sz]
  ring
end GTAll.Enumeration
