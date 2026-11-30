import GTAll.PhysicalHistorySurvivalAtom
namespace GTAll.Clocks
open MeasureTheory Set TopologicalSpace

/-- Events in the source whose pullback representation in the target past
is valid up to a null event of the original law. -/
def representedPast {Ω Y : Type*} [MeasurableSpace Ω] (P : Measure Ω) (U : Ω → Y)
    (N : MeasurableSpace Y) : MeasurableSpace Ω where
  MeasurableSet' E := ∃ B,MeasurableSet[N] B ∧ E=ᵐ[P] U ⁻¹' B
  measurableSet_empty := ⟨∅,@MeasurableSet.empty _ N,.rfl⟩
  measurableSet_compl := by
    rintro E ⟨B,m,eq⟩
    refine ⟨Bᶜ,m.compl,?_⟩
    filter_upwards [eq] with x hx
    exact propext (Iff.not (iff_of_eq hx))
  measurableSet_iUnion := by
    intro E hE
    choose B m eq using hE
    refine ⟨⋃ n,B n,MeasurableSet.iUnion m,?_⟩
    filter_upwards [ae_all_iff.mpr eq] with x hx
    apply propext
    change (x∈⋃ n,E n) ↔ U x∈⋃ n,B n
    simp only [mem_iUnion]
    exact exists_congr fun n => iff_of_eq (hx n)

theorem observed_natural_past_representation {I Ω Y D : Type*} [Preorder I]
    [m : MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace D] [TopologicalSpace D] [MetrizableSpace D] [BorelSpace D]
    (P : Measure Ω) (U : Ω → Y) (F : Filtration I (inferInstance : MeasurableSpace Y))
    (X : I → Ω → D) (Z : I → Y → D) (mx : ∀ t,StronglyMeasurable (X t))
    (mz : Adapted F Z) (agree : ∀ t,X t=ᵐ[P] Z t ∘ U)
    (t : I) {E : Set Ω} (past : MeasurableSet[Filtration.natural X mx t] E) :
    ∃ B,MeasurableSet[F t] B ∧ E=ᵐ[P] U ⁻¹' B := by
  have sub : Filtration.natural X mx t≤representedPast P U (F t) := by
    apply iSup₂_le
    rintro s st _ ⟨B,mB,rfl⟩
    refine ⟨Z s ⁻¹' B,F.mono st _ ((mz s).measurable mB),?_⟩
    filter_upwards [agree s] with x hx
    exact congrArg (fun z => z∈B) hx
  exact sub _ past

theorem martingale_descent_through_original_observations {I Ω Y : Type*} [Preorder I]
    [m : MeasurableSpace Ω] [n : MeasurableSpace Y] (P : Measure Ω) [IsProbabilityMeasure P]
    (Q : Measure Y) [IsProbabilityMeasure Q] (U : Ω → Y) (law : MeasurePreserving U P Q)
    (F : Filtration I m) (L : Filtration I n) (X : I → Ω → ℝ) (Z : I → Y → ℝ)
    (ad : Adapted F X) (mart : Martingale Z L Q) (agree : ∀ t,X t=ᵐ[P] Z t ∘ U)
    (past : ∀ t E,MeasurableSet[F t] E → ∃ B,MeasurableSet[L t] B ∧ E=ᵐ[P] U ⁻¹' B) :
    Martingale X F P := by
  have int (t) : Integrable (X t) P :=
    ((law.integrable_comp (mart.integrable t).aestronglyMeasurable).2 (mart.integrable t)).congr (agree t).symm
  refine ⟨ad,?_⟩
  intro s t st
  apply Filter.EventuallyEq.symm
  apply ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (int t) (fun _ _ _ => (int s).integrableOn) _ (ad s).aestronglyMeasurable
  intro E mE _
  obtain ⟨B,mB,eq⟩ := past s E mE
  have id (u : I) : (∫ x in E,X u x ∂P)=∫ y in B,Z u y ∂Q := by
    calc _ = ∫ x in U ⁻¹' B,X u x ∂P := setIntegral_congr_set eq
         _ = ∫ x in U ⁻¹' B,Z u (U x) ∂P := integral_congr_ae (ae_restrict_of_ae (agree u))
         _ = ∫ y in B,Z u y ∂Q := by
           have sm : AEStronglyMeasurable (Z u) (Measure.map U P) := law.map_eq.symm ▸ (mart.integrable u).aestronglyMeasurable
           rw [←law.map_eq]
           exact (setIntegral_map (L.le s _ mB) sm law.measurable.aemeasurable).symm
  exact (id s).trans ((mart.setIntegral_eq st mB).trans (id t).symm)
end GTAll.Clocks
