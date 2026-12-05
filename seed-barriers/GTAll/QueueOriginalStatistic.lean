import GTAll.QueueFullEnvironmentLaw

namespace GTAll.Service
open Finset MeasureTheory GTAll.Quenched GTAll.Marks GTAll.Clocks GTAll.Revealment
open Classical
local instance (priority := 2000) originalStatisticFinEq {n : ℕ} : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq
local instance originalStatisticSeedSpace {n : ℕ} : MeasurableSpace (Finset (Fin n)) := ⊤
local instance originalStatisticSeedDiscrete {n : ℕ} : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩

/-- The left side of eq:qc-sup on the original threshold and undirected
graph law. One graph is sampled. Its induced subgraph selects the seed
budget and its own remaining coordinates drive that sample's physical
service history alongside the independent cell fillers. -/
noncomputable def originalQueueExpectation (n N f : ℕ) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (p w : ℝ) (edge : p<1)
    (k : ∀ r : Fin n → ℕ,SimpleGraph (Ordinary r) → ℕ) (kn : ∀ r H,k r H≤n)
    (o : ∀ r : Fin n → ℕ,∀ H : SimpleGraph (Ordinary r),EarlyServiceOrders r H)
    (gate : ∀ r : Fin n → ℕ,Set (SimpleGraph (Ordinary r))) : ℝ :=
  let I := PhysicalCell (Fin n) f (Fintype.card (Fin n))
  let μ := coin p edge.le
  let T := Measure.pi (fun _ : Fin n => ν)
  let P := Measure.pi (fun _ : Address N (Fin n) => μ)
  let J := Measure.pi (fun _ : I => μ)
  let H (r : Fin n → ℕ) (x : Address N (Fin n) → Bool) := (graph x).induce {v | r v=1}
  let value (r : Fin n → ℕ) (x : Address N (Fin n) → Bool) (fill : I → Bool) :=
    if H r x∈gate r then
      let G := H r x
      let q := o r G
      let a := k r G
      ∫ S,min 1 (earlyGraphSupremum r G S q.delays q.initialOrder q.outsideScan q.componentOrder f a p
        (Sum.elim (fun e => x (.inl e.val)) fill)/w) ∂seeds a (by simpa only [Fintype.card_fin] using kn r G)
    else 0
  ∫ r,∫ z,value r z.1 z.2 ∂P.prod J ∂T

end GTAll.Service
