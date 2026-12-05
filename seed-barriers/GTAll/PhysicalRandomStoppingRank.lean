import GTAll.PhysicalRankCountingMartingale
import GTAll.RawInnovations
namespace GTAll.Clocks
open MeasureTheory Set Finset

/-- Allow the auxiliary endpoint rank tape to be visible initially. Conditionally
on it, the observation at calendar time t is its own stopped marked calendar. -/
def rankSectionFiltration {Y Ω I : Type*} [MeasurableSpace Y] [m : MeasurableSpace Ω] [Preorder I]
    (F : Y → Filtration I m) : Filtration I (inferInstance : MeasurableSpace (Y × Ω)) where
  seq t := {
    MeasurableSet' := fun E => MeasurableSet E ∧ ∀ y,MeasurableSet[F y t] (Prod.mk y ⁻¹' E)
    measurableSet_empty := ⟨MeasurableSet.empty,fun y => @MeasurableSet.empty Ω (F y t)⟩
    measurableSet_compl := fun E h => ⟨h.1.compl,fun y => (h.2 y).compl⟩
    measurableSet_iUnion := by
      intro es hs
      refine ⟨MeasurableSet.iUnion (fun i => (hs i).1),?_⟩
      intro y;rw [preimage_iUnion];exact MeasurableSet.iUnion (fun i => (hs i).2 y) }
  mono' := fun s t st E h => ⟨h.1,fun y => (F y).mono st _ (h.2 y)⟩
  le' := fun _ _ h => h.1

theorem finite_rank_mixture_martingale {Y Ω I : Type*} [MeasurableSpace Y] [Finite Y]
    [MeasurableSingletonClass Y] [m : MeasurableSpace Ω] [Preorder I]
    (P : Measure Y) [IsProbabilityMeasure P] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (F : Y → Filtration I m) (Z : Y → I → Ω → ℝ) (mart : ∀ y,Martingale (Z y) (F y) Q) :
    Martingale (fun t (p : Y × Ω) => Z p.1 t p.2) (rankSectionFiltration F) (P.prod Q) := by
  have meas (t : I) : Measurable (fun p : Y × Ω => Z p.1 t p.2) := by
    have h : Measurable (fun p : Ω × Y => Z p.2 t p.1) := measurable_from_prod_countable
      (fun y => (((mart y).adapted t).mono ((F y).le t)).measurable)
    exact h.comp measurable_swap
  have ad : Adapted (rankSectionFiltration F) (fun t (p : Y × Ω) => Z p.1 t p.2) := by
    intro t
    apply Measurable.stronglyMeasurable
    intro A hA
    exact ⟨meas t hA,fun y => ((mart y).adapted t).measurable hA⟩
  have int (t : I) : Integrable (fun p : Y × Ω => Z p.1 t p.2) (P.prod Q) :=
    (integrable_prod_iff (meas t).aestronglyMeasurable).mpr
      ⟨.of_forall (fun y => (mart y).integrable t),Integrable.of_finite⟩
  refine ⟨ad,?_⟩
  intro s t st
  apply Filter.EventuallyEq.symm
  apply ae_eq_condExp_of_forall_setIntegral_eq ((rankSectionFiltration F).le s) (int t)
    (fun _ _ _ => (int s).integrableOn) _ (ad s).aestronglyMeasurable
  intro E past _
  change MeasurableSet E ∧ ∀ y,MeasurableSet[F y s] (Prod.mk y ⁻¹' E) at past
  rw [←integral_indicator past.1,←integral_indicator past.1,
    integral_prod _ ((int s).indicator past.1),integral_prod _ ((int t).indicator past.1)]
  apply integral_congr_ae
  filter_upwards with y
  have turn (v : I) :
      (∫ x,E.indicator (fun p => Z p.1 v p.2) (y,x) ∂Q)=
        ∫ x in Prod.mk y ⁻¹' E,Z y v x ∂Q := by
    rw [←integral_indicator (past.1.preimage measurable_prodMk_left)]
    congr 1
  exact (turn s).trans (((mart y).setIntegral_eq st (past.2 y)).trans (turn t).symm)

theorem counting_at_random_physical_rank (k : ℕ) (H : RankTape (k+1) → ℕ) :
    Martingale (fun t (p : RankTape (k+1) × (Fin (k+1) → ℝ)) =>
      ∑ i ∈ univ.filter (fun i : Fin (k+1) => i.val<H p.1),netAtRank i t p.2)
      (rankSectionFiltration (fun r => rankCalendarFiltration (k+1) (H r)))
      ((rankLaw (k+1)).prod (waitingVectorLaw (k+1))) :=
  finite_rank_mixture_martingale _ _ (fun r => rankCalendarFiltration (k+1) (H r)) _
    (fun r => counting_at_all_physical_ranks k (H r))
end GTAll.Clocks
