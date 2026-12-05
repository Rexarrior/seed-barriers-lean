import GTAll.DeadlineMaskGeometry
import GTAll.DeadlineSeedErrorsAtU
import GTAll.DeadlineManuscriptStatement

namespace GTAll.Service
open Finset GTAll.Quenched GTAll.Clocks
open Classical
local instance (priority := 2000) graphMaskFinEq {n : ℕ} : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq
attribute [local irreducible] members expectedMass

/-- All broad and refined mask quantities, with the maximum, exact outside
population and the seeded-row losses, on the same frozen graph model. -/
theorem physical_mask_inputs {n k : ℕ} (r : Fin n → ℕ) (pos : ∀ v,0<r v)
    (H : SimpleGraph {v // r v=1}) [DecidableEq H.ConnectedComponent] (S : ExactSeeds n k)
    (ord scan : Equiv.Perm (Fin n)) (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n))
    {c d q B C_A a₀ C₀ C_m kH : ℝ} (cp : 0<c) (dp : 0<d) :
    let M := graphModel r H S.val (fun _ => 0) (labelOrder scan) (graphWalk r H walk) n (n+1) none
    let order := graphInitial r H S.val (labelOrder ord)
    let M₁ := ((univ.filter (fun v => r v=1)).card:ℝ)
    let M₂ := ((univ.filter (fun v => r v=2)).card:ℝ)
    let z (i : H.ConnectedComponent) := (members M i).card
    let S₂ := ∑ i,(z i:ℝ)^2
    let S₃ := ∑ i,(z i:ℝ)^3
    let L₂ := M.slow.filter (fun v => r v=2)
    let N := ((L₂ \ S.val).card:ℝ)
    manuscriptDeadlineMask M order c d q B C_A a₀ C₀ C_m kH →
    (M.slow.card:ℝ)=(n:ℝ)-M₁ ∧ (L₂.card:ℝ)=M₂ ∧ (L₂.card:ℝ)-N≤S.val.card ∧
      0≤1-M₁*(d/n) ∧ S₂∈Set.Icc (n/(2*c)) (2*n/c) ∧
      S₃∈Set.Icc (n*d^2/(2*c^3)) (2*n*d^2/c^3) ∧ M₂∈Set.Icc (n*q/2) (3*n*q/2) ∧
      (∀ i,(z i:ℝ)≤C_A*d^2*Real.log n) ∧ |S₂/n-1/c|≤a₀/(Real.log n)^2 ∧
      |M₂/(n*q)-1|≤a₀/(Real.log n)^2 := by
  let M := graphModel r H S.val (fun _ => 0) (labelOrder scan) (graphWalk r H walk) n (n+1) none
  let order := graphInitial r H S.val (labelOrder ord)
  dsimp only
  intro mask
  have broad := passing_mask_rectangle M order cp dp mask
  have pops := graph_deadline_populations r pos H S.val (fun _ => 0) (labelOrder scan) (graphWalk r H walk) n (n+1) none
  obtain ⟨size,rows,excluded⟩ := pops
  refine ⟨size,congrArg (fun t : Finset (Fin n) => (t.card:ℝ)) rows,?_,?_⟩
  · rw [rows]
    exact excluded
  · simpa only [Fintype.card_fin] using broad

end GTAll.Service
