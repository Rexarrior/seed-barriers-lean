import GTAll.QueueEnvironmentStatistic
namespace GTAll.Service
open Finset Set MeasureTheory GTAll.Quenched GTAll.Marks GTAll.Clocks GTAll.Revealment GTAll.Path
open Classical
attribute [local instance 2000] queueEnvFinEq
attribute [local instance] originalQueueEnvSpace originalQueueEnvDiscrete
/-- The frozen seed-averaged probability of a large residual on the original
early word is bounded by the same truncated moment controlled in qc-sup.
The bound holds on every observed graph at every legal integer budget. -/
theorem frozen_original_early_residual_tail {n : ℕ} (r : Fin n → ℕ) (H : SimpleGraph (Ordinary r))
    [DecidableEq H.ConnectedComponent] (o : EarlyServiceOrders r H) (f k : ℕ) (hk : k≤n)
    (w p u : ℝ) (wp : 0<w) (edge : p<1) (up : 0<u) (u1 : u≤1) :
    let D := randomEdges (univ.filter (fun v => 2≤r v))
    let I := PhysicalCell (Fin n) f (Fintype.card (Fin n))
    let P := Measure.pi (fun _ : ↥D ⊕ I => coin p edge.le)
    let σ := seeds (V:=Fin n) k (by simpa only [Fintype.card_fin] using hk)
    let E (z : Finset (Fin n) × (↥D ⊕ I → Bool)) :=
      earlyGraphSupremum r H z.1 o.delays o.initialOrder o.outsideScan o.componentOrder f k p z.2
    (σ.prod P).real {z | u*w<E z}≤frozenQueueStatistic r H o f k hk w p edge/u := by
  intro D I P σ E
  let Y z := min 1 (E z/w)
  have nn (z) : 0≤Y z := le_min zero_le_one (div_nonneg (running_nonneg _ _) wp.le)
  have inc : {z | u*w<E z}⊆{z | u≤Y z} := fun _ h => le_min u1 ((lt_div_iff₀ wp).mpr h).le
  have price := mul_meas_ge_le_integral_of_nonneg (μ:=σ.prod P) (f:=Y) (.of_forall nn) Integrable.of_finite u
  apply (measureReal_mono inc).trans
  apply (le_div_iff₀ up).mpr
  rw [mul_comm]
  exact price
end GTAll.Service
