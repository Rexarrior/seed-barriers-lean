import GTAll.QueueGraphFrozenObservable
import GTAll.QueueGraphMeanPrice

namespace GTAll.Service
open Finset MeasureTheory GTAll.Quenched GTAll.Marks GTAll.Clocks GTAll.Revealment GTAll.Path
open Classical
variable {n : ℕ}
local instance (priority := 2000) queueEnvFinEq : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq
local instance originalQueueEnvSpace : MeasurableSpace (Finset (Fin n)) := ⊤
local instance originalQueueEnvDiscrete : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩

/-- Frozen per-label durations and deterministic service orders of the
manuscript. None of these data reveal any free edge. -/
structure EarlyServiceOrders (r : Fin n → ℕ) (H : SimpleGraph (Ordinary r)) where
  delays : Fin n → ℝ
  initialOrder : Equiv.Perm (Fin n)
  outsideScan : Equiv.Perm (Fin n)
  componentOrder : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n)

/-- Actual conditional truncated supremum, before integrating the underlying
environment. The original Bernoulli edge law and exact seed law are fixed in
the definition; the private bits only complete cells left unused by exploration. -/
noncomputable def frozenQueueStatistic (r : Fin n → ℕ) (H : SimpleGraph (Ordinary r))
    [DecidableEq H.ConnectedComponent] (o : EarlyServiceOrders r H) (f k : ℕ) (hk : k≤n) (w p : ℝ) (edge : p<1) : ℝ :=
  let D := randomEdges (univ.filter (fun v => 2≤r v))
  let I := PhysicalCell (Fin n) f (Fintype.card (Fin n))
  let P := Measure.pi (fun _ : ↥D ⊕ I => coin p edge.le)
  let σ := seeds (V:=Fin n) k (by simpa only [Fintype.card_fin] using hk)
  ∫ z,min 1 (earlyGraphSupremum r H z.1 o.delays o.initialOrder o.outsideScan o.componentOrder f k p z.2/w) ∂σ.prod P

/-- The actual conditional truncated supremum belongs to [0,1] at every
environment and numerical choice of clocks, including off the good mask. -/
theorem frozen_queue_statistic_range (r : Fin n → ℕ) (H : SimpleGraph (Ordinary r))
    [DecidableEq H.ConnectedComponent] (o : EarlyServiceOrders r H) (f k : ℕ) (hk : k≤n)
    {w p : ℝ} (wp : 0<w) (edge : p<1) : frozenQueueStatistic r H o f k hk w p edge∈Set.Icc 0 1 := by
  unfold frozenQueueStatistic
  constructor
  · apply integral_nonneg
    intro z
    apply le_min zero_le_one
    apply div_nonneg _ wp.le
    unfold earlyGraphSupremum physicalQueueRemainder
    exact running_nonneg _ _
  · apply le_trans (integral_mono Integrable.of_finite (integrable_const (1:ℝ)) (fun x => min_le_left _ _))
    simp only [integral_const,measureReal_univ_eq_one,one_smul,le_refl]

end GTAll.Service
