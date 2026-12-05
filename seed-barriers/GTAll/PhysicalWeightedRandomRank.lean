import GTAll.PhysicalWeightedRankMartingale
import GTAll.PhysicalRandomStoppingRank
namespace GTAll.Clocks
open MeasureTheory Finset
theorem weighted_at_all_physical_ranks (k h : ℕ) {g F : ℝ → ℝ} (cg : Continuous g) (df : ∀ u,HasDerivAt F (g u) u) :
    Martingale (fun t w => ∑ i ∈ univ.filter (fun i : Fin (k+1) => i.val<h),weightedAtRank g F i t w)
      (rankCalendarFiltration (k+1) h) (waitingVectorLaw (k+1)) := by
  let S := univ.filter (fun i : Fin (k+1) => i.val<h)
  have sum (s : Finset (Fin (k+1))) (sub : s⊆S) :
      Martingale (fun t w => ∑ i ∈ s,weightedAtRank g F i t w)
        (rankCalendarFiltration (k+1) h) (waitingVectorLaw (k+1)) := by
    induction s using Finset.induction_on with
    | empty => simpa using martingale_zero ℝ (rankCalendarFiltration (k+1) h) (waitingVectorLaw (k+1))
    | @insert b s out ih =>
      have yes : b∈S := sub (Finset.mem_insert_self b s)
      have summ := (weighted_at_each_physical_rank b (Finset.mem_filter.mp yes).2 cg df).add
        (ih (Finset.Subset.trans (Finset.subset_insert _ _) sub))
      simpa only [Finset.sum_insert out,Pi.add_apply] using summ
  exact sum S (fun _ a => a)

theorem weighted_at_random_physical_rank (k : ℕ) (H : RankTape (k+1) → ℕ) {g F : ℝ → ℝ}
    (cg : Continuous g) (df : ∀ u,HasDerivAt F (g u) u) :
    Martingale (fun t (p : RankTape (k+1) × (Fin (k+1) → ℝ)) =>
      ∑ i ∈ univ.filter (fun i : Fin (k+1) => i.val<H p.1),weightedAtRank g F i t p.2)
      (rankSectionFiltration (fun r => rankCalendarFiltration (k+1) (H r)))
      ((rankLaw (k+1)).prod (waitingVectorLaw (k+1))) :=
  finite_rank_mixture_martingale _ _ (fun r => rankCalendarFiltration (k+1) (H r)) _
    (fun r => weighted_at_all_physical_ranks k (H r) cg df)

end GTAll.Clocks
