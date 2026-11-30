import GTAll.PhysicalRankDiagonalSquare
import GTAll.PhysicalRankCrossProducts
import GTAll.PhysicalWeightedRandomRank
namespace GTAll.Clocks
open MeasureTheory Finset

theorem sum_finite_martingales {I A Ω : Type*} [Preorder I] [m : MeasurableSpace Ω]
    (f : Filtration I m) (P : Measure Ω) (s : Finset A) (X : A → I → Ω → ℝ)
    (mart : ∀ a∈s,Martingale (X a) f P) : Martingale (fun t w => ∑ a ∈ s,X a t w) f P := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using martingale_zero ℝ f P
  | @insert a s out ih =>
    simpa only [Finset.sum_insert out,Pi.add_apply] using
      (mart a (mem_insert_self _ _)).add (ih (fun b hb => mart b (mem_insert_of_mem hb)))

theorem physical_rank_quadratic_compensation {k h : ℕ} (s : Finset (Fin (k+1)))
    (live : ∀ i∈s,i.val<h) {g F G : ℝ → ℝ} (cg : Continuous g) (df : ∀ u,HasDerivAt F (g u) u)
    (dg : ∀ u,HasDerivAt G ((g u)^2) u) :
    Martingale (fun t w => (∑ i ∈ s,weightedAtRank g F i t w)^2+∑ i ∈ s,negBracketAtRank G i t w)
      (rankCalendarFiltration (k+1) h) (waitingVectorLaw (k+1)) := by
  induction s using Finset.induction_on with
  | empty => simpa using martingale_zero ℝ (rankCalendarFiltration (k+1) h) (waitingVectorLaw (k+1))
  | @insert i s out ih =>
    have il := live i (mem_insert_self _ _)
    have sl (b) (hb : b∈s) := live b (mem_insert_of_mem hb)
    have cross (b) (hb : b∈s) : Martingale (fun t w => weightedAtRank g F i t w*weightedAtRank g F b t w)
        (rankCalendarFiltration (k+1) h) (waitingVectorLaw (k+1)) := by
      have ne : i≠b := fun eq => out (eq ▸ hb)
      rcases lt_or_gt_of_ne ne with prior|after
      · exact distinct_physical_rank_product_martingale prior (sl b hb) cg df
      · simpa only [mul_comm] using distinct_physical_rank_product_martingale after il cg df
    have cs := (sum_finite_martingales _ _ s _ cross).smul (2:ℝ)
    have all := ((single_physical_rank_square_martingale i il cg df dg).add (ih sl)).add cs
    convert all using 1
    funext t w
    simp only [Finset.sum_insert out,Pi.add_apply,Pi.smul_apply,smul_eq_mul,←Finset.mul_sum]
    ring

theorem random_physical_rank_quadratic_compensation (k : ℕ) (H : RankTape (k+1) → ℕ)
    {g F G : ℝ → ℝ} (cg : Continuous g) (df : ∀ u,HasDerivAt F (g u) u) (dg : ∀ u,HasDerivAt G ((g u)^2) u) :
    let S := fun r => univ.filter (fun i : Fin (k+1) => i.val<H r)
    Martingale (fun t (p : RankTape (k+1) × (Fin (k+1) → ℝ)) =>
      (∑ i ∈ S p.1,weightedAtRank g F i t p.2)^2+∑ i ∈ S p.1,negBracketAtRank G i t p.2)
      (rankSectionFiltration (fun r => rankCalendarFiltration (k+1) (H r)))
      ((rankLaw (k+1)).prod (waitingVectorLaw (k+1))) := by
  intro S
  exact finite_rank_mixture_martingale _ _ (fun r => rankCalendarFiltration (k+1) (H r)) _
    (fun r => physical_rank_quadratic_compensation (S r) (fun _ mem => (mem_filter.mp mem).2) cg df dg)
end GTAll.Clocks
