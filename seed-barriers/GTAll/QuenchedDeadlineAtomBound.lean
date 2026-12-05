import GTAll.DeadlineAllClaims
namespace GTAll.Service
open Finset Filter Topology Real MeasureTheory GTAll.Quenched GTAll.Clocks GTAll.Revealment GTAll.Marks
open Classical
local instance (priority := 2000) selectedAtomFinEq {n : ℕ} : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq
set_option maxHeartbeats 1000000
attribute [local irreducible] fullState withDelay graphModel 

/-- Original graph atom and joint rank/service success, with the exact manuscript roundings. -/
noncomputable def originalDeadlineAtomBound {n k : ℕ} (r : Fin n → ℕ)
    (H : SimpleGraph {v // r v=1}) [DecidableEq H.ConnectedComponent] (S : ExactSeeds n k)
    (ord scan : Equiv.Perm (Fin n)) (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n))
    (d q c B J K₀ kH F C c₇ c₈ : ℝ) (edge : d/n<1) : Prop :=
  let M := graphModel r H S.val (fun _ => 0) (labelOrder scan) (graphWalk r H walk) n (n+1) none
  let order := graphInitial r H S.val (labelOrder ord)
  let S₂ := ∑ j : H.ConnectedComponent,((members M j).card:ℝ)^2
  let S₃ := ∑ j : H.ConnectedComponent,((members M j).card:ℝ)^3
  let M₂ := ((univ.filter (fun v => r v=2)).card:ℝ)
  let ρ := retainedMass (1+(d/n)*S₂) (S₂/n*kH) ((d/n)^2*S₃)
  let ψ (i : ℕ) := kH*M.slow.card/n+M₂*(d/n)^2*(ρ i)^2/2-i
  let ℓ := log n
  let Δ := (B*n/d^4)/ℓ^2
  let τ := ∑ i∈range ⌊F-J*Δ⌋₊,(ψ i)⁻¹
  let l := ⌊F-(J+1)*Δ⌋₊
  let u := ⌈F-(J-1)*Δ⌉₊
  let cap := ⌊(1-4/ℓ^2)*min (ρ F) (c*n/(q*d^3))⌋₊
  let K := ⌈K₀*n/(q*d^4)⌉₊
  let P := Measure.pi (fun _ : Address n (Fin n) => coin (d/n) edge.le)
  let matchH (x : Address n (Fin n) → Bool) := (graph x).induce {v | r v=1}=H
  let ok (s : State (Fin n) H.ConnectedComponent) :=
    l≤s.services ∧ s.services<u ∧ u<K ∧ s.history.length≤cap
  0<P.real {x | matchH x} ∧
  1-(C*(n+1)*exp (-c₇*n/(d^5*ℓ^10))+C*exp (-c₈*n/(d^4*ℓ^2)))≤
    (P.prod (clockProduct n)).real {x | matchH x.1 ∧
      ok (fullState (withDelay M x.2) order (fun e => x.1 (.inl e)) τ)} / P.real {x | matchH x}

theorem original_deadline_bound_of_free {n k : ℕ} (r : Fin n → ℕ)
    (H : SimpleGraph {v // r v=1}) [DecidableEq H.ConnectedComponent] (S : ExactSeeds n k)
    (ord scan : Equiv.Perm (Fin n)) (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n))
    (d q c B J K₀ kH F C c₇ c₈ : ℝ) (dp : 0<d/n) (edge : d/n<1)
    (bound : paperDeadlineConclusion r H S ord scan walk d q c B J K₀ kH F C c₇ c₈ edge) :
    originalDeadlineAtomBound r H S ord scan walk d q c B J K₀ kH F C c₇ c₈ edge := by
  unfold originalDeadlineAtomBound
  intro M order S₂ S₃ M₂ ρ ψ ℓ Δ τ l u cap K P matchH ok
  obtain ⟨mass,law⟩ := actual_graph_conditional_deadline r H S ord scan walk l u K cap τ dp edge
  exact ⟨mass,le_trans bound law.symm.le⟩


end GTAll.Service
