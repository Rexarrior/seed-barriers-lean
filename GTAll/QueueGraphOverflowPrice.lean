import GTAll.QueueGraphFrozenObservable
import GTAll.QueueScaledSeedOverflow

namespace GTAll.Service
open Finset MeasureTheory Real GTAll.Quenched GTAll.Clocks GTAll.Revealment
open Classical
variable {n : ℕ}
local instance (priority := 2000) queueRankPriceVertexEq : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq
local instance queueRankPriceSpace : MeasurableSpace (Finset (Fin n)) := ⊤
local instance queueRankPriceDiscrete : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩
attribute [local irreducible] ordinaryPower ordinaryBlock

/-- The exceptional event used by the original graph sample estimate has
the same joint seed-and-word cost, after the seed budget is fixed by the
environment. Uses the actual graph powers and actual rounded rank. -/
theorem original_graph_overflow_price (r : Fin n → ℕ) (H : SimpleGraph {v // r v=1})
    [DecidableEq H.ConnectedComponent] (delay : Fin n → ℝ) (ord scan : Equiv.Perm (Fin n))
    (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n)) (f k : ℕ) (hk : k≤n)
    {B d : ℝ} (np : 0<(n:ℝ)) (d1 : 1≤d) (bn : 0≤B) (edge : d/n<1)
    (two : ordinaryPower H 2≤B*n) (three : ordinaryPower H 3≤B*n*d^2)
    (rows : (f:ℝ)≤B*n/d^4) (budget : (k:ℝ)≤B*n/d^4) :
    let L := univ.filter (fun v => 2≤r v)
    let D := randomEdges L
    let I := PhysicalCell (Fin n) f (Fintype.card (Fin n))
    let P := Measure.pi (fun _ : ↥D ⊕ I => coin (d/n) edge.le)
    let σ := seeds (V:=Fin n) k (by simpa only [Fintype.card_fin] using hk)
    let R := ⌈(B+2*B^2+2)*(n/d^3)⌉₊
    (σ.prod P).real {x | R<earlyGraphRank r H x.1 delay ord scan walk f x.2}≤17*B^2*(d^5/n) := by
  have bound := original_seed_rank_overflow_at_scale k hk r H delay ord scan walk f np d1 bn edge
  dsimp only at bound
  simp only [original_service_component_power] at bound
  have size : (k:ℝ)/n≤B/d^4 := (div_le_iff₀ np).mpr (budget.trans_eq (by ring))
  have cost := bound two three size rows
  dsimp only [earlyGraphRank]
  simp only [original_terminal_rank_identity]
  convert cost using 2
  ext x
  simp only [Set.mem_setOf_eq]
  norm_cast

end GTAll.Service
