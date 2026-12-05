import GTAll.DeadlineFixedDurationRank
import GTAll.DeadlineAdmissionTransfer
import GTAll.DeadlineMeasurableWindow
import GTAll.DeadlineSliceTransfer
import GTAll.ClockDistinct
import GTAll.DeadlineRankJoint

namespace GTAll.Service
open Finset MeasureTheory Set GTAll.Revealment GTAll.Clocks Real
open Classical
local instance (priority := 2000) rankFinEq {n : ℕ} : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq

set_option maxHeartbeats 1600000 in
/-- For every frozen original graph environment and exact seed set, the probability
of both service failures or a mass failure at the real deadline is bounded by the
unconditional iid rectangle's explicit rank-test failure and two clock tails.
Private fills and all numerical delays have been integrated out. -/
theorem original_deadline_from_iid_rectangle {n k : ℕ} (r : Vertex n → ℕ) (positive : ∀ v,0<r v)
    (H : SimpleGraph {v // r v=1}) [DecidableEq H.ConnectedComponent] (S : ExactSeeds n k)
    (ord scan : Equiv.Perm (Vertex n)) (walk : H.ConnectedComponent → Vertex n → Equiv.Perm (Vertex n))
    (l u K cap : ℕ) (lu : l≤u) (up : 0<u) (uK : u<K) (uf : u≤n+1) (τ : ℝ) (ψ : ℕ → ℝ)
    {p a m U e : ℝ} (hp : 0<p) (h1 : p<1) (mp : 0<m) (vp : 0<U) (ep : 0<e)
    (slack : 2*a≤m) (an : 0≤a) (lower : ∀ i<u,m≤ψ i)
    (varL : prefixSum u l (fun i => ((ψ i)⁻¹)^2)≤U) (varU : prefixSum u u (fun i => ((ψ i)⁻¹)^2)≤U)
    (left : prefixSum u l (fun i => (ψ i)⁻¹)+(e+2*a*U)≤τ)
    (right : τ≤prefixSum u u (fun i => (ψ i)⁻¹)-(e+2*a*U)) :
    let M := graphModel r H S.val (fun _ => 0) (labelOrder scan) (graphWalk r H walk) n (n+1) none
    let order := graphInitial r H S.val (labelOrder ord)
    let I := randomEdges M.slow
    let P := (cube (fun _ : ↥I => p) (fun _ => ⟨hp,h1⟩)).prod (clockProduct n)
    let W := Measure.pi (fun _ : PhysicalCell (Fin n) u (Fintype.card (Fin n)) => coin p h1.le)
    let st (z : Bits ↥I × (Vertex n → ℝ)) := fullState (withDelay M z.2) order (liftFree I z.1) τ
    P.real {z | ¬(l≤(st z).services ∧ (st z).services<u ∧ u<K ∧ (st z).history.length≤cap)} ≤
      W.real {w | ¬wordRankTest M order u u cap ψ a w}+4*exp (-min (e^2/(8*(4*U))) (e/(4*(2/m)))) := by
  let M := graphModel r H S.val (fun _ => 0) (labelOrder scan) (graphWalk r H walk) n (n+1) none
  let order := graphInitial r H S.val (labelOrder ord)
  let I := randomEdges M.slow
  let B := cube (fun _ : ↥I => p) (fun _ => ⟨hp,h1⟩)
  let P := B.prod (clockProduct n)
  let W := Measure.pi (fun _ : PhysicalCell (Fin n) u (Fintype.card (Fin n)) => coin p h1.le)
  let δ := W.real {w | ¬wordRankTest M order u u cap ψ a w}
  let bad (d : Fin n → ℝ) := {b : Bits ↥I | ¬physicalRankTest (withDelay M d) (liftFree I b) order u u cap ψ a}
  have geo : Geometry M := by
    constructor
    · intro v hv
      have ht : 2≤r v := (mem_filter.mp hv).2
      simp [M,graphModel,ordinaryComponent,show r v≠1 by omega]
    · intro c root v; simp [M,graphModel,graphWalk,labelOrder_covers]
    · intro c root; exact (labelOrder_unique (walk c root)).filter _
  have uniq := graph_initial_nodup r H S.val (labelOrder ord) (labelOrder_unique _)
  have fixed : ∀ a∈order,M.component a.2=some a.1 := by
    rintro ⟨c,v⟩ h; exact ((graph_initial_mem r H S.val _ v c).mp h).2.1
  have all : ∀ a∈order,∀ v,M.component v=some a.1 → (a.1,v)∈order := by
    rintro ⟨c,v⟩ h w hw
    exact (graph_initial_mem r H S.val _ w c).mpr ⟨labelOrder_covers _ _,hw,((graph_initial_mem r H S.val _ v c).mp h).2.2⟩
  have part (v) : M.component v=none → v∈M.slow := by
    have hv := positive v
    by_cases one : r v=1 <;> simp [M,graphModel,ordinaryComponent,one]; omega
  have slices (d : Fin n → ℝ) : B.real (bad d)≤δ :=
    fixed_duration_rank_failure (withDelay M d) ⟨geo.slow,geo.walk_mem,geo.walk_nodup⟩ part (fun v _ => positive v)
      order uniq fixed all (labelOrder_covers scan) u u cap le_rfl rfl (by simp [M,withDelay,graphModel]) uf ψ a
      (fun i hi => by linarith [lower i hi]) (coin p h1.le)
  have charge := joint_physical_rank_budget M geo order uniq fixed rfl rfl rfl l u K cap lu up uK uf τ ψ a m U e δ
    measureReal_nonneg lower varL varU left right B slices
  exact charge.trans (add_le_add_left (original_joint_endpoint_cost r H S ord scan walk l u ψ hp h1 mp vp ep slack an) δ)

end GTAll.Service
