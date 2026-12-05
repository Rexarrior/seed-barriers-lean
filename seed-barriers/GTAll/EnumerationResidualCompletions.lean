import GTAll.EnumerationAfterExposedPairs
namespace GTAll.Enumeration
open Finset GTAll.Pairing
open scoped Classical
variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Bijection for a fixed transcript of exposed pairs. The specified
ends are closed under the witnessed pairing. Every perfect pairing of
the complement gives exactly one original completion of that transcript. -/
noncomputable def completionsAtLockedEnds (f : Perfect E) (L : Finset E)
    (closed : ∀ i∈L,f.val i∈L) :
    {g : Perfect E // ∀ i∈L,g.val i=f.val i} ≃ Perfect ↥(Lᶜ) := by
  classical
  let keep (g : {g : Perfect E // ∀ i∈L,g.val i=f.val i}) (i : ↥(Lᶜ)) : ↥(Lᶜ) :=
    ⟨g.val.val i.val,mem_compl.mpr (fun hi => (mem_compl.mp i.property) (by
      have h := closed _ hi
      rw [←g.property _ hi,g.val.property.reverse _ (mem_univ _)] at h
      exact h))⟩
  let restrict (g : {g : Perfect E // ∀ i∈L,g.val i=f.val i}) : Perfect ↥(Lᶜ) :=
    ⟨keep g,⟨fun _ _ => mem_univ _,fun i _ eq => g.val.property.moves i.val (mem_univ _) (congrArg Subtype.val eq),
      fun i _ => Subtype.ext (g.val.property.reverse i.val (mem_univ _))⟩⟩
  let paste (t : Perfect ↥(Lᶜ)) (i : E) : E := if hi : i∈L then f.val i else (t.val ⟨i,mem_compl.mpr hi⟩).val
  have pasted (t : Perfect ↥(Lᶜ)) : Mate univ (paste t) := by
    refine ⟨fun _ _ => mem_univ _,?_,?_⟩
    · intro i _
      by_cases hi : i∈L
      · simpa only [paste,dif_pos hi] using f.property.moves i (mem_univ _)
      · intro eq
        exact t.property.moves ⟨i,mem_compl.mpr hi⟩ (mem_univ _) (Subtype.ext (by simpa only [paste,dif_neg hi] using eq))
    · intro i _
      by_cases hi : i∈L
      · simp only [paste,dif_pos hi,dif_pos (closed i hi),f.property.reverse i (mem_univ _)]
      · let j : ↥(Lᶜ) := ⟨i,mem_compl.mpr hi⟩
        have free : (t.val j).val∉L := mem_compl.mp (t.val j).property
        simpa only [paste,dif_neg hi,dif_neg free,j] using congrArg Subtype.val (t.property.reverse j (mem_univ _))
  let extend (t : Perfect ↥(Lᶜ)) : {g : Perfect E // ∀ i∈L,g.val i=f.val i} :=
    ⟨⟨paste t,pasted t⟩,fun i hi => dif_pos hi⟩
  refine ⟨restrict,extend,?_,?_⟩
  · intro g
    apply Subtype.ext
    apply Subtype.ext
    funext i
    by_cases hi : i∈L
    · exact (dif_pos hi).trans (g.property i hi).symm
    · exact dif_neg hi
  · intro t
    apply Subtype.ext
    funext i
    apply Subtype.ext
    exact dif_neg (mem_compl.mp i.property)

/-- A transcript recorded by one representative of each known pair
automatically has a closed locked set, including loops of vertex ownership. -/
theorem locked_exposed_pairs_closed (f : Perfect E) (X : Finset E) :
    ∀ i∈X∪X.image f.val,f.val i∈X∪X.image f.val := by
  intro i hi
  rcases mem_union.mp hi with h | h
  · exact mem_union_right _ (mem_image_of_mem _ h)
  · obtain ⟨j,hj,eq⟩ := mem_image.mp h
    rw [←eq,f.property.reverse j (mem_univ _)]
    exact mem_union_left _ hj

/-- Exact count identity for every event on the unexposed matching.
Both sides use the actual finite pairing spaces, with no limit or
approximation and including an empty complement. -/
theorem conditional_residual_event_card (f : Perfect E) (L : Finset E) (closed : ∀ i∈L,f.val i∈L)
    (A : Set (Perfect ↥(Lᶜ))) :
    let e := completionsAtLockedEnds f L closed
    Nat.card {g : {g : Perfect E // ∀ i∈L,g.val i=f.val i} // e g∈A}=Nat.card A ∧
    Nat.card {g : Perfect E // ∀ i∈L,g.val i=f.val i}=Nat.card (Perfect ↥(Lᶜ)) := by
  intro e
  exact ⟨Nat.card_congr (e.subtypeEquiv (fun _ => Iff.rfl)),Nat.card_congr e⟩
end GTAll.Enumeration
