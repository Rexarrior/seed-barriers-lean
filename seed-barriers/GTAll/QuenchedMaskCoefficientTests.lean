import GTAll.OriginalPassingSelectedCenter
import GTAll.ReferenceActualServiceGate
namespace GTAll.Service
open Finset MeasureTheory Real GTAll.Quenched GTAll.Clocks GTAll.Marks
open Classical
local instance (priority := 2000) maskTestFinEq {n : ℕ} : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq
set_option maxHeartbeats 700000

theorem ordinary_root_block_card_eq {n : ℕ} (r : Fin n → ℕ) (H : SimpleGraph (Ordinary r))
    [DecidableEq H.ConnectedComponent] (v : Ordinary r) :
    (ordinaryBlock r H (H.connectedComponentMk v)).card=ordinaryRootSize H v := by
  unfold ordinaryBlock ordinaryRootSize
  rw [card_map]
  apply congrArg Finset.card
  ext u
  simp only [mem_filter,mem_univ,true_and,SimpleGraph.ConnectedComponent.eq]
  exact SimpleGraph.reachable_comm

/-- The first five clauses of the actual mask expressed exclusively by
observable threshold counts and ordinary graph component sizes. -/
theorem graph_mask_observable_tests {n k : ℕ} (r : Fin n → ℕ) (H : SimpleGraph (Ordinary r))
    [DecidableEq H.ConnectedComponent] (S : ExactSeeds n k) (ord scan : Equiv.Perm (Fin n))
    (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n)) (c d q B D a₀ C₀ C_m kH : ℝ) :
    let M := graphModel r H S.val (fun _ => 0) (labelOrder scan) (graphWalk r H walk) n (n+1) none
    let order := graphInitial r H S.val (labelOrder ord)
    manuscriptDeadlineMask M order c d q B D a₀ C₀ C_m kH →
    |d*(1-((univ.filter (fun v => r v=1)).card:ℝ)*(d/n))-c|≤c/8 ∧
    ((univ.filter (fun v => r v=2)).card:ℝ)∈Set.Icc (n*q/2) (3*n*q/2) ∧
    ordinaryPower H 2∈Set.Icc (n/(2*c)) (2*n/c) ∧
    ordinaryPower H 3∈Set.Icc (n*d^2/(2*c^3)) (2*n*d^2/c^3) ∧
    ∀ v : Ordinary r,(ordinaryRootSize H v:ℝ)≤D*d^2*log n := by
  intro M order mask
  unfold manuscriptDeadlineMask at mask
  obtain ⟨first,sus,third,second,size,_⟩ := mask
  have p (j : ℕ) := original_service_component_power r H S.val (fun _ => 0) (labelOrder scan) (graphWalk r H walk) n (n+1) j
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [Fintype.card_fin] using first
  · simpa only [Fintype.card_fin] using second
  · rw [←p 2]
    simpa only [Fintype.card_fin] using sus
  · rw [←p 3]
    simpa only [Fintype.card_fin] using third
  · intro v
    have cut := size (H.connectedComponentMk v)
    change ((members M (H.connectedComponentMk v)).card:ℝ)≤D*d^2*log (Fintype.card (Fin n)) at cut
    rw [Fintype.card_fin,graph_members_ordinary_block,ordinary_root_block_card_eq] at cut
    exact cut
end GTAll.Service
