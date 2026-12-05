import GTAll.EnumerationExactDefectMass
namespace GTAll.Enumeration
open MeasureTheory Finset GTAll.Pairing
open scoped Classical

/-- Two distinct canonically ordered candidate loops are either incompatible
or use four distinct stubs. This gives their correct without-replacement
joint price under the actual uniform pairing law even if they overlap. -/
theorem ordered_pair_intersection_price {E : Type*} [Fintype E] [LinearOrder E]
    [Nonempty (Perfect E)] [MeasurableSpace (Perfect E)] [DiscreteMeasurableSpace (Perfect E)]
    {a b c d : E} (ab : a<b) (cd : c<d) (ne : (a,b)≠(c,d)) :
    let P := (PMF.uniformOfFintype (Perfect E)).toMeasure
    P.real {f : Perfect E | f.val a=b ∧ f.val c=d}≤
      1/(((Fintype.card E-3:ℕ):ℝ)*((Fintype.card E-1:ℕ):ℝ)) := by
  classical
  intro P
  let S := {f : Perfect E | f.val a=b ∧ f.val c=d}
  by_cases present : S.Nonempty
  · obtain ⟨f,ha,hc⟩ := present
    have fb : f.val b=a := ha ▸ f.property.reverse a (mem_univ _)
    have fd : f.val d=c := hc ▸ f.property.reverse c (mem_univ _)
    have ac : a≠c := fun eq => ne (Prod.ext eq ((ha.symm.trans (congrArg f.val eq)).trans hc))
    have bd : b≠d := fun eq => ac ((fb.symm.trans (congrArg f.val eq)).trans fd)
    have ad : a≠d := by
      intro eq
      have bc := (ha.symm.trans (congrArg f.val eq)).trans fd
      exact (not_lt_of_ge ((eq ▸ ab : d<b).le)) (bc.symm ▸ cd : b<d)
    have bc : b≠c := fun eq => ad ((fb.symm.trans (congrArg f.val eq)).trans hc)
    exact (exact_two_pairs ab.ne cd.ne ac ad bc bd).le
  · have empty := Set.not_nonempty_iff_eq_empty.mp present
    change P.real S≤_
    rw [empty,measureReal_empty]; positivity
end GTAll.Enumeration
