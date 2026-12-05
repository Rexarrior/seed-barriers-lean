import GTAll.PhysicalPredictableVersion
namespace GTAll.Clocks
open MeasureTheory Set
/-- Equality with the standard bounded-rectangle presentation of the
predictable sigma algebra, including its time-zero section. -/
theorem predictable_space_eq_standard_rectangles {Ω : Type*} [m : MeasurableSpace Ω] (F : Filtration NNReal m) :
    physicalPredictableSpace F=MeasurableSpace.generateFrom {S |
      (∃ A,MeasurableSet[F 0] A ∧ S=({0}:Set NNReal) ×ˢ A) ∨
      ∃ s t : NNReal,∃ A,MeasurableSet[F s] A ∧ S=Ioc s t ×ˢ A} := by
  apply le_antisymm
  · apply MeasurableSpace.generateFrom_le
    rintro S (⟨A,mA,rfl⟩|⟨s,A,mA,rfl⟩)
    · exact MeasurableSpace.measurableSet_generateFrom (Or.inl ⟨A,mA,rfl⟩)
    · have eq : Ioi s ×ˢ A=⋃ j : ℕ,Ioc s (j:NNReal) ×ˢ A := by
        ext p;simp only [mem_prod,mem_Ioi,mem_iUnion,mem_Ioc]
        constructor
        · rintro ⟨lt,ma⟩;obtain ⟨j,hj⟩ := exists_nat_ge p.1;exact ⟨j,⟨lt,hj⟩,ma⟩
        · rintro ⟨_,⟨lt,_⟩,ma⟩;exact ⟨lt,ma⟩
      rw [eq]
      exact MeasurableSet.iUnion (fun j => MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨s,(j:NNReal),A,mA,rfl⟩))
  · apply MeasurableSpace.generateFrom_le
    rintro S (⟨A,mA,rfl⟩|⟨s,t,A,ma,rfl⟩)
    · exact MeasurableSpace.measurableSet_generateFrom (Or.inl ⟨A,mA,rfl⟩)
    · by_cases before : s≤t
      · exact predictable_standard_rectangle F before ma
      · rw [Ioc_eq_empty_of_le (le_of_not_ge before),empty_prod]
        exact @MeasurableSet.empty _ (physicalPredictableSpace F)
end GTAll.Clocks
