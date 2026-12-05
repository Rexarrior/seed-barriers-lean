import GTAll.QueueEnvironmentStatistic

namespace GTAll.Service
open Finset Real MeasureTheory GTAll.Quenched GTAll.Marks GTAll.Clocks GTAll.Revealment GTAll.Path
open Classical
variable {n : ℕ}
local instance (priority := 2000) frozenBandPriceFinEq : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq
local instance frozenBandPriceSpace : MeasurableSpace (Finset (Fin n)) := ⊤
local instance frozenBandPriceDiscrete : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩

/-- The conditional expectation of the entire original early supremum at
one fixed environment and numerical duration vector. All seed and rank
costs are paid. Only the original seed-averaged profile depends on H. -/
theorem frozen_statistic_price (r : Fin n → ℕ) (H : SimpleGraph {v // r v=1})
    [DecidableEq H.ConnectedComponent] (order : EarlyServiceOrders r H) (f k : ℕ) (hk : k≤n)
    {B d w : ℝ} (np : 0<(n:ℝ)) (d1 : 1≤d) (bn : 0≤B) (wp : 0<w) (edge : d/n<1)
    (two : ordinaryPower H 2≤B*n) (three : ordinaryPower H 3≤B*n*d^2)
    (rows : (f:ℝ)≤B*n/d^4) (budget : (k:ℝ)≤B*n/d^4) :
    let L := univ.filter (fun v => 2≤r v)
    let σ := seeds (V:=Fin n) k (by simpa only [Fintype.card_fin] using hk)
    let C₁ := B+2*B^2+2
    let R := ⌈C₁*(n/d^3)⌉₊
    let A := C₁+1
    let D₀ := A+B+3*B^2+B^3
    let Δ := (2*A+D₀)/2
    let m := ∫ S,running (profileError (ordinaryBlock r H) (d/n) ((k:ℝ)/n) S) f ∂σ
    R≤n → (R:ℝ)≤A*n/d^3 → (Lᶜ.card:ℝ)≤B*n/d →
    frozenQueueStatistic r H order f k hk w (d/n) edge≤
      17*B^2*(d^5/n)+(B*sqrt n/d^2+
        (4*A*sqrt n/d^2+(4*A^3/3+B*A^2/2)*(n/d^6)+A/2+8*B^2*d)+(Δ/d)*m)/w := by
  dsimp only
  intro room rank size
  unfold frozenQueueStatistic
  exact original_graph_mean_queue_price r H order.delays order.initialOrder order.outsideScan order.componentOrder
    f k hk np d1 bn wp edge two three rows budget room rank size

end GTAll.Service
