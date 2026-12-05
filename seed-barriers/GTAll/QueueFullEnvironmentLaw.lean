import GTAll.QueueFullGraphResampling
import GTAll.QueueEnvironmentStatistic
import GTAll.QueueFullGraphWord

namespace GTAll.Service
open Finset MeasureTheory Real GTAll.Quenched GTAll.Marks GTAll.Clocks GTAll.Revealment
open Classical
local instance (priority := 2000) fullQueueEnvironmentFinEq {n : ℕ} : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq
local instance fullQueueEnvironmentSpace {n : ℕ} : MeasurableSpace (Finset (Fin n)) := ⊤
local instance fullQueueEnvironmentDiscrete {n : ℕ} : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩

/-- Equality of the original joint expectation (thresholds, full undirected
bits including those used to reveal H, fill, exact seeds) and its restricted
frozen integral. The gate and the budget may depend on H and the thresholds.
The same full graph supplies the yet-unseen edge bits to the algorithm. -/
theorem original_full_early_queue_law (n N f : ℕ) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    {p w : ℝ} (wp : 0<w) (edge : p<1)
    (k : ∀ r : Fin n → ℕ,SimpleGraph (Ordinary r) → ℕ) (kn : ∀ r H,k r H≤n)
    (o : ∀ r : Fin n → ℕ,∀ H : SimpleGraph (Ordinary r),EarlyServiceOrders r H)
    (gate : ∀ r : Fin n → ℕ,Set (SimpleGraph (Ordinary r))) :
    let I := PhysicalCell (Fin n) f (Fintype.card (Fin n))
    let μ := coin p edge.le
    let T := Measure.pi (fun _ : Fin n => ν)
    let P := Measure.pi (fun _ : Address N (Fin n) => μ)
    let J := Measure.pi (fun _ : I => μ)
    let H (r : Fin n → ℕ) (x : Address N (Fin n) → Bool) := (graph x).induce {v | r v=1}
    let A := {z : (Fin n → ℕ) × (Address N (Fin n) → Bool) | H z.1 z.2∈gate z.1}
    let value (r : Fin n → ℕ) (x : Address N (Fin n) → Bool) (fill : I → Bool) :=
      if H r x∈gate r then
        let G := H r x
        let q := o r G
        let a := k r G
        ∫ S,min 1 (earlyGraphSupremum r G S q.delays q.initialOrder q.outsideScan q.componentOrder f a p
          (Sum.elim (fun e => x (.inl e.val)) fill)/w) ∂seeds a (by simpa only [Fintype.card_fin] using kn r G)
      else 0
    (∫ r,∫ z,value r z.1 z.2 ∂P.prod J ∂T)=
      ∫ z in A,frozenQueueStatistic z.1 (H z.1 z.2) (o z.1 (H z.1 z.2)) f (k z.1 (H z.1 z.2)) (kn z.1 (H z.1 z.2)) w p edge ∂T.prod P := by
  let I := PhysicalCell (Fin n) f (Fintype.card (Fin n))
  let μ := coin p edge.le
  let T := Measure.pi (fun _ : Fin n => ν)
  let P := Measure.pi (fun _ : Address N (Fin n) => μ)
  let J := Measure.pi (fun _ : I => μ)
  let H (r : Fin n → ℕ) (x : Address N (Fin n) → Bool) := (graph x).induce {v | r v=1}
  let A := {z : (Fin n → ℕ) × (Address N (Fin n) → Bool) | H z.1 z.2∈gate z.1}
  let X (z : (Fin n → ℕ) × (Address N (Fin n) → Bool)) :=
    frozenQueueStatistic z.1 (H z.1 z.2) (o z.1 (H z.1 z.2)) f (k z.1 (H z.1 z.2)) (kn z.1 (H z.1 z.2)) w p edge
  have ix : Integrable X (T.prod P) := by
    apply (integrable_const (1:ℝ)).mono' (measurable_of_countable X).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun z => by
      have b := frozen_queue_statistic_range z.1 (H z.1 z.2) (o z.1 (H z.1 z.2)) f (k z.1 (H z.1 z.2)) (kn _ _) wp edge
      exact (Real.norm_of_nonneg b.1).le.trans b.2)
  let obs (r : Fin n → ℕ) (G : SimpleGraph (Ordinary r)) (S : Finset (Fin n))
      (x : ↥(randomEdges (univ.filter (fun v => 2≤r v))) ⊕ I → Bool) :=
    if G∈gate r then
      let q := o r G
      min 1 (earlyGraphSupremum r G S q.delays q.initialOrder q.outsideScan q.componentOrder f (k r G) p x/w)
    else 0
  dsimp only
  change _=∫ z in A,X z ∂T.prod P
  rw [←integral_indicator MeasurableSet.of_discrete,integral_prod _ (ix.indicator MeasurableSet.of_discrete)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro r
  have same := original_graph_frozen_expectation N r μ (k r) (fun G => by simpa only [Fintype.card_fin] using kn r G) (obs r)
  convert same using 1
  · apply integral_congr_ae
    apply Filter.Eventually.of_forall
    rintro ⟨x,y⟩
    by_cases good : H r x∈gate r
    · simp only [obs,H] at good ⊢
      simp only [if_pos good]
    · simp only [H] at good ⊢
      simp [obs,good]
  · apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro x
    by_cases good : H r x∈gate r
    · have yes : (r,x)∈A := good
      dsimp only [H] at good
      simp only [Set.indicator_of_mem yes,obs,if_pos good]
      rfl
    · have no : (r,x)∉A := good
      dsimp only [H] at good
      simp only [Set.indicator_of_not_mem no,obs,if_neg good,integral_zero]

end GTAll.Service
