import GTAll.EnumerationExactDefectMass
namespace GTAll.Enumeration
open Finset MeasureTheory GTAll.Pairing
variable {E : Type*} [Fintype E] [DecidableEq E]
private abbrev Remainder (s : Finset E) := {x : E // x∉s}

/-- Matchings extending an arbitrary prescribed partial pairing correspond
bijectively to unrestricted matchings of the remaining labelled ends. -/
def partialPairingCompletion (s : Finset E) (a : Perfect ↥s) :
    {f : Perfect E // ∀ x : ↥s,f.val x.val=(a.val x).val} ≃ Perfect (Remainder s) := by
  let Has (f : Perfect E) := ∀ x : ↥s,f.val x.val=(a.val x).val
  have closed (f : Perfect E) (ok : Has f) (x : Remainder s) : f.val x.val∉s := by
    intro inside
    let y : ↥s := ⟨f.val x.val,inside⟩
    have eq : x.val=(a.val y).val := (f.property.reverse _ (mem_univ _)).symm.trans (ok y)
    exact x.property (eq ▸ (a.val y).property)
  let restrict (f : Perfect E) (ok : Has f) : Perfect (Remainder s) :=
    ⟨fun x => ⟨f.val x.val,closed f ok x⟩,fun _ _ => mem_univ _,
      fun x _ eq => f.property.moves _ (mem_univ _) (congrArg Subtype.val eq),
      fun x _ => Subtype.ext (f.property.reverse x.val (mem_univ _))⟩
  let combine (b : Perfect (Remainder s)) (x : E) :=
    if h : x∈s then (a.val ⟨x,h⟩).val else (b.val ⟨x,h⟩).val
  have yes (b : Perfect (Remainder s)) (x : ↥s) : combine b x.val=(a.val x).val := dif_pos x.property
  have no (b : Perfect (Remainder s)) (x : Remainder s) : combine b x.val=(b.val x).val := dif_neg x.property
  let extend (b : Perfect (Remainder s)) : Perfect E := ⟨combine b,fun _ _ => mem_univ _,by
    intro x _ eq
    by_cases h : x∈s
    · exact a.property.moves ⟨x,h⟩ (mem_univ _) (Subtype.ext ((yes b ⟨x,h⟩).symm.trans eq))
    · exact b.property.moves ⟨x,h⟩ (mem_univ _) (Subtype.ext ((no b ⟨x,h⟩).symm.trans eq)),by
    intro x _
    by_cases h : x∈s
    · let y : ↥s := ⟨x,h⟩
      calc combine b (combine b x) = combine b (a.val y).val := congrArg (combine b) (yes b y)
           _ = (a.val (a.val y)).val := yes b (a.val y)
           _ = x := congrArg Subtype.val (a.property.reverse y (mem_univ _))
    · let y : Remainder s := ⟨x,h⟩
      calc combine b (combine b x) = combine b (b.val y).val := congrArg (combine b) (no b y)
           _ = (b.val (b.val y)).val := no b (b.val y)
           _ = x := congrArg Subtype.val (b.property.reverse y (mem_univ _))⟩
  refine ⟨fun f => restrict f.val f.property,fun b => ⟨extend b,yes b⟩,?_,?_⟩
  · intro f
    apply Subtype.ext
    apply Subtype.ext
    funext x
    by_cases h : x∈s
    · exact (yes _ ⟨x,h⟩).trans (f.property ⟨x,h⟩).symm
    · exact no _ ⟨x,h⟩
  · intro b
    apply Subtype.ext
    funext x
    exact Subtype.ext (no b x)

open scoped Classical

/-- Exact probability for any compatible family of prescribed stub pairs,
including the empty family and a prescribed perfect matching of all ends. -/
theorem exact_partial_pairing_mass [Nonempty (Perfect E)] [MeasurableSpace (Perfect E)]
    [DiscreteMeasurableSpace (Perfect E)] (s : Finset E) (a : Perfect ↥s) :
    (PMF.uniformOfFintype (Perfect E)).toMeasure.real {f : Perfect E | ∀ x : ↥s,f.val x.val=(a.val x).val} =
      (Fintype.card (Perfect {x : E // x∉s}):ℝ)/Fintype.card (Perfect E) := by
  classical
  let T := {f : Perfect E | ∀ x : ↥s,f.val x.val=(a.val x).val}
  have sz : Fintype.card T=Fintype.card (Perfect {x : E // x∉s}) :=
    Fintype.card_congr (partialPairingCompletion s a)
  change (PMF.uniformOfFintype (Perfect E)).toMeasure.real T=_
  rw [measureReal_def,PMF.toMeasure_uniformOfFintype_apply T MeasurableSet.of_discrete,ENNReal.toReal_div]
  simp only [ENNReal.toReal_natCast,sz]
end GTAll.Enumeration
