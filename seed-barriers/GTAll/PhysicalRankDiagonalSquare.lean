import GTAll.PhysicalCalendarTestTransfer
import GTAll.PhysicalWeightedStageSquare
namespace GTAll.Clocks
open MeasureTheory Set

theorem single_physical_rank_square_martingale {k h : ℕ} (i : Fin (k+1)) (live : i.val<h)
    {g F G : ℝ → ℝ} (cg : Continuous g) (df : ∀ u,HasDerivAt F (g u) u)
    (dg : ∀ u,HasDerivAt G ((g u)^2) u) :
    Martingale (fun t w => (weightedAtRank g F i t w)^2+negBracketAtRank G i t w)
      (rankCalendarFiltration (k+1) h) (waitingVectorLaw (k+1)) := by
  have cf : Continuous F := continuous_iff_continuousAt.mpr fun u => (df u).continuousAt
  have cv : Continuous G := continuous_iff_continuousAt.mpr fun u => (dg u).continuousAt
  have ad : Adapted (rankCalendarFiltration (k+1) h)
      (fun t w => (weightedAtRank g F i t w)^2+negBracketAtRank G i t w) := fun t =>
    ((weighted_at_rank_adapted i live cg cf t).pow 2).add
      (weighted_at_rank_adapted i live continuous_const cv t)
  apply calendar_martingale_from_censored_sections i _ ad
  · intro t
    obtain ⟨B,hB⟩ := weighted_rank_uniform_bound i t cg cf
    obtain ⟨C,hC⟩ := weighted_rank_uniform_bound i t (g:=fun _ => (0:ℝ)) continuous_const cv
    apply (integrable_const (B^2+C)).mono' ((ad t).mono ((rankCalendarFiltration (k+1) h).le t)).aestronglyMeasurable
    filter_upwards with w
    apply (abs_add_le _ _).trans (add_le_add _ (hC w))
    simpa only [abs_pow] using pow_le_pow_left₀ (abs_nonneg _) (hB w) 2
  · intro T
    let e := isolatedGap i
    let start := fun y => rankEntry (e.symm (y,0)) i
    let r := (otherPartners i:ℝ)+1
    let L := fun y => beforeStage 0 r (start y) F
    let H := fun y => afterStage 0 r (start y) g F
    let V := fun y u => r*(G (start y+u)-G (start y))
    refine ⟨fun y t x => censoredValue (fun u => (H y u)^2-V y u) (fun u => (L y u)^2-V y u) t x,
      fun y => stage_square_antiderivative_martingale (otherPartners i) 0 (start y) cg df dg,?_⟩
    intro u _
    have pos := (coordinate_law (fun j : Fin (k+1) => gapLaw (otherPartners j)) i).quasiMeasurePreserving.ae (gap_positive _)
    filter_upwards [pos] with w pw
    simpa only [zero_add] using isolated_square_matches i u w 0 g F G pw
end GTAll.Clocks
