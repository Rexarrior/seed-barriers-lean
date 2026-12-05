import GTAll.PhysicalWeightedRankMartingale
namespace GTAll.Clocks
open MeasureTheory Set
/-- The frozen section can depend on the final deterministic horizon. Its
values at both compared dates must agree with the same adapted process. -/
theorem calendar_martingale_from_censored_sections {k h : ℕ} (i : Fin (k+1))
    (X : NNReal → (Fin (k+1) → ℝ) → ℝ)
    (ad : Adapted (rankCalendarFiltration (k+1) h) X)
    (int : ∀ u,Integrable (X u) (waitingVectorLaw (k+1)))
    (sections : ∀ T : NNReal,∃ Z : (Fin k → ℝ) → NNReal → ℝ → ℝ,
      (∀ y,Martingale (Z y) survivingClockFiltration (gapLaw (otherPartners i))) ∧
      ∀ u≤T,(fun w => let p := isolatedGap i w;Z p.1 (gapAge i u p.1) p.2)=ᵐ[waitingVectorLaw (k+1)] X u) :
    Martingale X (rankCalendarFiltration (k+1) h) (waitingVectorLaw (k+1)) := by
  refine ⟨ad,?_⟩
  intro s t st
  obtain ⟨Z,mart,agree⟩ := sections t
  apply Filter.EventuallyEq.symm
  apply ae_eq_condExp_of_forall_setIntegral_eq ((rankCalendarFiltration (k+1) h).le s)
    (int t) (fun _ _ _ => (int s).integrableOn) _ (ad s).aestronglyMeasurable
  intro E past _
  have incr := independent_coordinate_past_test i (gapAge i s) (gapAge i t)
    (fun y => Real.toNNReal_mono (sub_le_sub_right (show (s:ℝ)≤t from st) _))
    Z mart E ((rankCalendarFiltration (k+1) h).le s _ past) (rank_calendar_past_surviving h i s past) (by
      intro u hu
      rcases hu with eq|eq
      · subst u;exact (int s).congr (agree s st).symm
      · have id : u=gapAge i t := Set.mem_singleton_iff.mp eq
        subst u;exact (int t).congr (agree t le_rfl).symm)
  have replace (u : NNReal) (bound : u≤t) :
      (∫ w in E,let p := isolatedGap i w;Z p.1 (gapAge i u p.1) p.2 ∂waitingVectorLaw (k+1))=
      ∫ w in E,X u w ∂waitingVectorLaw (k+1) :=
    integral_congr_ae (ae_restrict_of_ae (agree u bound))
  exact (replace s st).symm.trans (incr.trans (replace t le_rfl))
end GTAll.Clocks
