import GTAll.QueueGraphFrozenObservable
import GTAll.QueueFrozenPaidSample

namespace GTAll.Service
open Finset MeasureTheory Real GTAll.Quenched GTAll.Path GTAll.Revealment
open Classical
variable {n : ℕ}
local instance (priority := 2000) queueSamplePriceVertexEq : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq
attribute [local irreducible] ordinaryPower ordinaryBlock physicalQueueRemainder physicalWord retainedMass

/-- Fixed-seed price on the labelled induced graph with the original frozen
durations. The remaining profile cost uses exactly the labelled summand of
the established integrated qc-profile estimate. -/
theorem original_graph_sample_price (r : Fin n → ℕ) (H : SimpleGraph {v // r v=1})
    [DecidableEq H.ConnectedComponent] (S : Finset (Fin n)) (delay : Fin n → ℝ) (ord scan : Equiv.Perm (Fin n))
    (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n)) (f R k : ℕ) (hk : S.card=k)
    {A B d w : ℝ} (np : 0<(n:ℝ)) (d1 : 1≤d) (wp : 0<w) (an : 0≤A) (bn : 0≤B)
    (edge : d/n<1) (room : R≤n) (two : ordinaryPower H 2≤B*n) (three : ordinaryPower H 3≤B*n*d^2)
    (rank : (R:ℝ)≤A*n/d^3) (rows : (f:ℝ)≤B*n/d^4) (budget : (k:ℝ)≤B*n/d^4) :
    let L := univ.filter (fun v => 2≤r v)
    let D := randomEdges L
    let I := PhysicalCell (Fin n) f (Fintype.card (Fin n))
    let P := Measure.pi (fun _ : ↥D ⊕ I => coin (d/n) edge.le)
    (∫ x,min 1 (earlyGraphSupremum r H S delay ord scan walk f k (d/n) x / w) ∂P)≤
      P.real {x | R<earlyGraphRank r H S delay ord scan walk f x}+
      (|((L∩S).card:ℝ)-k*L.card/n|+
       (4*A*sqrt n/d^2+(4*A^3/3+B*A^2/2)*(n/d^6)+A/2+8*B^2*d)+
       ((2*A+(A+B+3*B^2+B^3))/2)/d*running (profileError (ordinaryBlock r H) (d/n) ((k:ℝ)/n) S) f)/w := by
  let M := graphModel r H S delay (labelOrder scan) (graphWalk r H walk) n (n+1) none
  let order := graphInitial r H S (labelOrder ord)
  have geo : Geometry M := by
    constructor
    · intro v hv
      have ht : 2≤r v := (mem_filter.mp hv).2
      simp [M,graphModel,ordinaryComponent,show r v≠1 by omega]
    · intro c root v; simp [M,graphModel,graphWalk,labelOrder_covers]
    · intro c root; exact (labelOrder_unique (walk c root)).filter _
  have valid : ∀ a∈order,M.component a.2=some a.1 := by
    rintro ⟨c,v⟩ hv
    exact ((graph_initial_mem r H S _ v c).mp hv).2.1
  have sc (j : ℕ) : (∑ c : H.ConnectedComponent,((members M c).card:ℝ)^j)=ordinaryPower H j :=
    original_service_component_power r H S delay _ _ n (n+1) j
  have cards : M.seed.card=k := hk
  have law := physical_queue_price_sample M geo (fun _ hv => (mem_filter.mp hv).2) order
    (graph_initial_nodup r H S _ (labelOrder_unique _)) valid f R
    (by simpa only [Fintype.card_fin] using room) d1 wp an bn
  dsimp only at law
  simp only [Fintype.card_fin,sc,cards] at law
  have price := law np edge two three rank rows budget
  have profile := physical_sample_profile_maximum r H S delay ord scan walk (d/n) k f hk
  dsimp only at profile
  rw [profile] at price
  exact price

end GTAll.Service
