import GTAll.InitialSimplicity
namespace GTAll.Enumeration
open Finset MeasureTheory GTAll.Pairing GTAll.Clocks GTAll.GraphPorts
open scoped Classical

/-- Identify the actual uniform-pairing probability with the original
normalized labelled-stub count, also when the list has isolated vertices. -/
theorem uniform_pairing_mass_is_labelled_count (D : PairingInstance) (k : 0<D.pairs)
    [Nonempty (Perfect (Fin (2*D.pairs)))] [MeasurableSpace (Perfect (Fin (2*D.pairs)))]
    [DiscreteMeasurableSpace (Perfect (Fin (2*D.pairs)))] :
    (PMF.uniformOfFintype (Perfect (Fin (2*D.pairs)))).toMeasure.real
      {f : Perfect (Fin (2*D.pairs)) | SimpleEnds D.owner f.val}=D.simpleMass := by
  let E := Fin (2*D.pairs)
  let A := {f : Perfect E | SimpleEnds D.owner f.val}
  change (PMF.uniformOfFintype (Perfect E)).toMeasure.real A=D.simpleMass
  have count : Fintype.card A=(simpleMates D.owner).card := by
    let bij : A ≃ ↥(simpleMates D.owner) := {
      toFun := fun t => ⟨t.val.val,mem_filter.mpr ⟨mem_univ _,t.val.property,t.property⟩⟩
      invFun := fun t => ⟨⟨t.val,(mem_filter.mp t.property).2.1⟩,(mem_filter.mp t.property).2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    exact (Fintype.card_congr bij).trans (Fintype.card_coe _)
  have norm := physical_normalization D k
  change (Fintype.card (Perfect E):ℝ)*_=1 at norm
  rw [measureReal_def,PMF.toMeasure_uniformOfFintype_apply A MeasurableSet.of_discrete,ENNReal.toReal_div]
  simp only [ENNReal.toReal_natCast,count,PairingInstance.simpleMass]
  apply (div_eq_iff (by positivity)).mpr
  linear_combination -((simpleMates D.owner).card:ℝ)*norm
end GTAll.Enumeration
