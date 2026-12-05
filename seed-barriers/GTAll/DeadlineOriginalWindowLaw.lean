import GTAll.DeadlineOriginalWindow

namespace GTAll.Service
open Finset MeasureTheory Set GTAll.Revealment GTAll.Clocks Real
open Classical
local instance (priority := 2000) windowLawFinEq {n : ℕ} : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq

/-- Under the original joint distribution, every deadline failure is charged
to discrete admission or to the two physical clock tails. The probability of
the discrete bad event is left explicit at each fixed environment and seed set. -/
theorem original_window_failure_bound {n k : ℕ} (r : Vertex n → ℕ)
    (H : SimpleGraph {v // r v=1}) [DecidableEq H.ConnectedComponent] (S : ExactSeeds n k)
    (ord scan : Equiv.Perm (Vertex n)) (walk : H.ConnectedComponent → Vertex n → Equiv.Perm (Vertex n))
    (l u K cap : ℕ) (lu : l≤u) (up : 0<u) (uK : u<K) (τ : ℝ) (ψ : ℕ → ℝ)
    {p a m U e : ℝ} (hp : 0<p) (h1 : p<1) (mp : 0<m) (vp : 0<U) (ep : 0<e)
    (slack : 2*a≤m) (an : 0≤a) :
    let M := graphModel r H S.val (fun _ => 0) (labelOrder scan) (graphWalk r H walk) n (n+1) none
    let order := graphInitial r H S.val (labelOrder ord)
    let I := randomEdges M.slow
    let P := (cube (fun _ : ↥I => p) (fun _ => ⟨hp,h1⟩)).prod (clockProduct n)
    let G := {z : Bits ↥I × (Vertex n → ℝ) | windowAdmitted M (liftFree I z.1) order
      (n+1) l u cap τ ψ a m U e z.2}
    let st (z : Bits ↥I × (Vertex n → ℝ)) := fullState (withDelay M z.2) order (liftFree I z.1) τ
    P.real {z | ¬(l≤(st z).services ∧ (st z).services<u ∧ u<K ∧ (st z).history.length≤cap)} ≤
      P.real Gᶜ+4*exp (-min (e^2/(8*(4*U))) (e/(4*(2/m)))) := by
  let M := graphModel r H S.val (fun _ => 0) (labelOrder scan) (graphWalk r H walk) n (n+1) none
  let order := graphInitial r H S.val (labelOrder ord)
  let I := randomEdges M.slow
  let Ω := Bits ↥I × (Vertex n → ℝ)
  let P := (cube (fun _ : ↥I => p) (fun _ => ⟨hp,h1⟩)).prod (clockProduct n)
  let G := {z : Ω | windowAdmitted M (liftFree I z.1) order (n+1) l u cap τ ψ a m U e z.2}
  let E := {z : Ω | z.2∈physicalEndpointException M (liftFree I z.1) order u l ψ a m U e ∨
      z.2∈physicalEndpointException M (liftFree I z.1) order u u ψ a m U e}
  let st (z : Ω) := fullState (withDelay M z.2) order (liftFree I z.1) τ
  let D := {z : Ω | ¬(l≤(st z).services ∧ (st z).services<u ∧ u<K ∧ (st z).history.length≤cap)}
  have sub : D⊆Gᶜ∪E := by
    intro z fail
    by_contra no
    have good : z∈G := by by_contra bad; exact no (Or.inl bad)
    have outside : z∉E := fun h => no (Or.inr h)
    have result := admitted_physical_window M rfl (liftFree I z.1) order (n+1) l u K cap lu up uK τ ψ a m U e
      z.2 good (fun h => outside (Or.inl h)) (fun h => outside (Or.inr h))
    apply fail
    simpa [st,fullState,Fintype.card_fin,M,graphModel,withCaps,withDelay,through] using result
  exact (measureReal_mono (μ:=P) sub).trans ((measureReal_union_le _ _).trans
    (add_le_add_left (original_joint_endpoint_cost r H S ord scan walk l u ψ hp h1 mp vp ep slack an) _))

end GTAll.Service
