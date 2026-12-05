import GTAll.QuenchedOriginalQueueResidualTail
namespace GTAll.Service
open Finset Set MeasureTheory Real GTAll.Quenched GTAll.Marks GTAll.Clocks GTAll.Revealment
open Classical
attribute [local instance 2000] queueEnvFinEq
attribute [local instance] originalQueueEnvSpace originalQueueEnvDiscrete

/-- A tolerance chosen from the frozen observation. The conditional
disagreement probability is bounded by the square root of the actual
truncated residual moment. The positive floor handles zero moments. -/
theorem original_queue_tail_at_frozen_tolerance {n : ℕ}
    (r : Fin n → ℕ) (H : SimpleGraph (Ordinary r)) [DecidableEq H.ConnectedComponent]
    (o : EarlyServiceOrders r H) (f k : ℕ) (hk : k≤n) {w p tick : ℝ}
    (wp : 0<w) (edge : p<1) (tp : 0<tick) (t1 : tick≤1) :
    let D := randomEdges (univ.filter (fun v => 2≤r v))
    let I := PhysicalCell (Fin n) f (Fintype.card (Fin n))
    let P := Measure.pi (fun _ : ↥D ⊕ I => coin p edge.le)
    let σ := seeds (V:=Fin n) k (by simpa only [Fintype.card_fin] using hk)
    let m := frozenQueueStatistic r H o f k hk w p edge
    let u := max (sqrt m) tick
    (σ.prod P).real {z | u*w<earlyGraphSupremum r H z.1 o.delays o.initialOrder o.outsideScan o.componentOrder f k p z.2}
      ≤sqrt m := by
  intro D I P σ m u
  have range := frozen_queue_statistic_range r H o f k hk wp edge
  have root : sqrt m≤1 := (sqrt_le_iff.mpr ⟨zero_le_one,by simpa using range.2⟩)
  have pos : 0<u := tp.trans_le (le_max_right _ _)
  apply (frozen_original_early_residual_tail r H o f k hk w p u wp edge pos (max_le root t1)).trans
  apply (div_le_iff₀ pos).mpr
  calc m = sqrt m*sqrt m := (mul_self_sqrt range.1).symm
       _ ≤ sqrt m*u := mul_le_mul_of_nonneg_left (le_max_left _ _) (sqrt_nonneg _)
end GTAll.Service
