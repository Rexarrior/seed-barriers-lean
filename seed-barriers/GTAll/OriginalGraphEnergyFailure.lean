import GTAll.OriginalDeadlineCapEvent
import GTAll.DeadlineAllClaims

namespace GTAll.Service
open Finset MeasureTheory Real GTAll.Quenched GTAll.Clocks GTAll.Revealment
open Classical
local instance (priority := 2000) energyFailureFinEq {n : ℕ} : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq
set_option maxHeartbeats 800000

/-- The physical probability in the exact form required by Appendix A,
including its cube of untouched edges, full exponential clock law and
the smaller floored cap. The common-deadline conclusion is used at
the same frozen graph and exact seed set. -/
theorem physical_deadline_energy_event {n k : ℕ} (r : Fin n → ℕ)
    (H : SimpleGraph {v // r v=1}) [DecidableEq H.ConnectedComponent] (S : ExactSeeds n k)
    (ord scan : Equiv.Perm (Fin n)) (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n))
    (d q c B J K₀ kH F C c₇ c₈ : ℝ) (hp : 0<d/n) (edge : d/n<1)
    (success : paperDeadlineConclusion r H S ord scan walk d q c B J K₀ kH F C c₇ c₈ edge) :
    let M := graphModel r H S.val (fun _ => 0) (labelOrder scan) (graphWalk r H walk) n (n+1) none
    let order := graphInitial r H S.val (labelOrder ord)
    let S₂ := ∑ j : H.ConnectedComponent,((members M j).card:ℝ)^2
    let S₃ := ∑ j : H.ConnectedComponent,((members M j).card:ℝ)^3
    let M₂ := ((univ.filter (fun v => r v=2)).card:ℝ)
    let p := d/n
    let ρ := retainedMass (1+p*S₂) (S₂/n*kH) (p^2*S₃)
    let ψ (i : ℕ) := kH*M.slow.card/n+M₂*p^2*(ρ i)^2/2-i
    let ℓ := log n
    let Δ := (B*n/d^4)/ℓ^2
    let τ := ∑ i∈range ⌊F-J*Δ⌋₊,(ψ i)⁻¹
    let cap := ⌊(1-4/ℓ^2)*min (ρ F) (c*n/(q*d^3))⌋₊
    let K := ⌈K₀*n/(q*d^4)⌉₊
    let N := graphModel r H S.val (fun _ => 0) (labelOrder scan) (graphWalk r H walk) cap K (some τ)
    let I := randomEdges N.slow
    let P := (cube (fun _ : ↥I => p) (fun _ => ⟨hp,edge⟩)).prod (clockProduct n)
    P.real {z | crossesCaps (withDelay N z.2) order (liftFree I z.1) τ}≤
      C*(n+1)*exp (-c₇*n/(d^5*ℓ^10))+C*exp (-c₈*n/(d^4*ℓ^2)) := by
  intro M order S₂ S₃ M₂ p ρ ψ ℓ Δ τ cap K N I P
  let η := C*(n+1)*exp (-c₇*n/(d^5*ℓ^10))+C*exp (-c₈*n/(d^4*ℓ^2))
  have geo : Geometry N := by
    constructor
    · intro v hv
      have ht : 2≤r v := (mem_filter.mp hv).2
      simp [N,graphModel,ordinaryComponent,show r v≠1 by omega]
    · intro c root v; simp [N,graphModel,graphWalk,labelOrder_covers]
    · intro c root; exact (labelOrder_unique (walk c root)).filter _
  have uniq := graph_initial_nodup r H S.val _ (labelOrder_unique ord)
  have fixed : ∀ z∈order,N.component z.2=some z.1 := by
    rintro ⟨j,v⟩ hv
    exact ((graph_initial_mem r H S.val _ v j).mp hv).2.1
  exact deadline_pays_energy_failure N geo order uniq fixed (fun v (ω : Fin n → ℝ) => ω v)
    (fun v => measurable_pi_apply v) τ η ⌊F-(J+1)*Δ⌋₊ ⌈F-(J-1)*Δ⌉₊ P success

end GTAll.Service
