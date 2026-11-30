import GTAll.ReferenceReachedRank
import GTAll.QueueGraphPowerIdentities

namespace GTAll.Service
open Finset MeasureTheory GTAll.Quenched GTAll.Marks GTAll.Clocks GTAll.Revealment
open Classical
variable {n : ℕ}
local instance (priority := 2000) reachedEq : DecidableEq (Fin n) := (inferInstance : LinearOrder (Fin n)).toDecidableEq

/-- Uniform at fixed thresholds, their actual induced component graph, seeds,
durations and orders. At the literal floored outside horizon, the probability
that the original scheduler reaches it but has small total rank is O(d⁵/n).
There are no padding bits or independent resampling in the conclusion. -/
theorem original_outside_rank_shortfall (r : Fin n → ℕ) (positive : ∀ v,0<r v)
    (H : SimpleGraph {v // r v=1}) [DecidableEq H.ConnectedComponent] (S : Finset (Fin n))
    (delay : Fin n → ℝ) (ord scan : Equiv.Perm (Fin n)) (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n))
    {d c L B : ℝ} (np : 0<(n:ℝ)) (dp : 0<d) (cp : 0<c) (lp : 0≤L) (p1 : d/n<1)
    (big : 8*c*(L+1)≤B) (deg : 8*B/c^2≤d) (size : 2≤B*n/d^4)
    (second : (n:ℝ)/(2*c)≤ordinaryPower H 2) (third : ordinaryPower H 3≤2*n*d^2/c^3) :
    let M := graphModel r H S delay (labelOrder scan) (graphWalk r H walk) n (n+1) none
    let D := randomEdges M.slow
    let order := graphInitial r H S (labelOrder ord)
    let s := initial order ∅
    let f := ⌊B*n/d^4⌋₊
    let qs (b : ↥D → Bool) := bundles M ∅ ∅ (liftFree D b) f s
    (Measure.pi (fun _ : ↥D => coin (d/n) p1.le)).real {b | (qs b).length=f ∧
      ((qs b).foldl (appendBundle M) s).history.length≤⌊L*n/d^3⌋₊}≤(32*B/c^3)*d^5/n := by
  intro M D order s f qs
  have geom : Geometry M := by
    constructor
    · intro v hv
      have ht : 2≤r v := (Finset.mem_filter.mp hv).2
      simp [M,graphModel,ordinaryComponent,show r v≠1 by omega]
    · intro c root v; simp [M,graphModel,graphWalk,labelOrder_covers]
    · intro c root; exact (labelOrder_unique (walk c root)).filter _
  have part (v : Fin n) : M.component v=none → v∈M.slow := by
    have h := positive v
    by_cases one : r v=1 <;> simp [M,graphModel,ordinaryComponent,one]; omega
  have fixed : ∀ a∈order,M.component a.2=some a.1 := by
    rintro ⟨c,u⟩ h; exact ((graph_initial_mem r H S _ u c).mp h).2.1
  have all : ∀ a∈order,∀ v,M.component v=some a.1 → (a.1,v)∈order := by
    rintro ⟨c,u⟩ h v hv
    exact (graph_initial_mem r H S _ v c).mpr ⟨labelOrder_covers _ _,hv,((graph_initial_mem r H S _ u c).mp h).2.2⟩
  have pow (j : ℕ) : (∑ k : H.ConnectedComponent,((members M k).card:ℝ)^j)=ordinaryPower H j :=
    original_service_component_power r H S delay (labelOrder scan) (graphWalk r H walk) n (n+1) j
  have sc := unseeded_shortfall_scales np dp cp lp big deg size second third
  have price := observed_reached_shortfall M geom part (fun v _ => positive v) order
    (graph_initial_nodup r H S _ (labelOrder_unique ord)) fixed all (labelOrder_covers scan) f (div_pos dp np) p1
    (div_pos np (pow_pos dp 3)) (r:=(⌊L*n/d^3⌋₊:ℝ)) (by simpa only [pow] using sc.1)
  apply (measureReal_mono ?_).trans (price.trans ?_)
  · rintro b ⟨hit,hist⟩
    exact ⟨hit,Nat.cast_le.mpr hist⟩
  · simpa only [pow] using sc.2

end GTAll.Service
