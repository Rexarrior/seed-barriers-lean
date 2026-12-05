import GTAll.DeadlineManuscriptMask
import GTAll.RetainedCenterExistence

namespace GTAll.Service
open Finset MeasureTheory GTAll.Quenched GTAll.Clocks GTAll.Revealment Real
open Classical
local instance (priority := 2000) paperDeadlineFinEq {n : ℕ} : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq

/-- The single frozen-instance conclusion of lem:qc-deadline with the
manuscript's exact rank rounding, full services at τ, both original caps and
the original unrevealed edge and duration law. No fillers in the event. -/
noncomputable def paperDeadlineConclusion {n k : ℕ} (r : Fin n → ℕ)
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
  let D := randomEdges M.slow
  let P := (Measure.pi (fun _ : ↥D => coin (d/n) edge.le)).prod (clockProduct n)
  let st (z : Bits ↥D × (Fin n → ℝ)) := fullState (withDelay M z.2) order (liftFree D z.1) τ
  1-(C*(n+1)*exp (-c₇*n/(d^5*ℓ^10))+C*exp (-c₈*n/(d^4*ℓ^2)))≤
    P.real {z | l≤(st z).services ∧ (st z).services<u ∧ u<K ∧ (st z).history.length≤cap}

/-- The source-level uniform obligation for one sequence and a fixed admissible
choice of constants. This is a proposition to be proved. The common constants
and n₀ precede every frozen environment, exact seed sample, and q₂. The
stationary center is specified only by its defining zero minimum. -/
def PaperDeadlineUniform (d : ℕ → ℝ) (qmin c B J K₀ C_A a₀ C₀ C_m : ℝ) : Prop :=
  ∃ C>0,∃ c₇>0,∃ c₈>0,∀ᶠ n : ℕ in Filter.atTop,
    0<d n/n ∧ d n/n<1 ∧ ∀ (q : ℝ), q∈Set.Icc qmin 1 →
    ∀ (k : ℕ) (r : Fin n → ℕ), (∀ v,0<r v) →
    ∀ (H : SimpleGraph {v // r v=1}) [DecidableEq H.ConnectedComponent] (S : ExactSeeds n k)
      (ord scan : Equiv.Perm (Fin n)) (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n)) (kH F : ℝ),
    let M := graphModel r H S.val (fun _ => 0) (labelOrder scan) (graphWalk r H walk) n (n+1) none
    let order := graphInitial r H S.val (labelOrder ord)
    let S₂ := ∑ j : H.ConnectedComponent,((members M j).card:ℝ)^2
    let S₃ := ∑ j : H.ConnectedComponent,((members M j).card:ℝ)^3
    let M₂ := ((univ.filter (fun v => r v=2)).card:ℝ)
    RetainedCenter ((M.slow.card:ℝ)/n) (M₂*(d n/n)^2) (1+(d n/n)*S₂) (S₂/n) ((d n/n)^2*S₃)
      (B*n/(d n)^4) kH F →
    manuscriptDeadlineMask M order c (d n) q B C_A a₀ C₀ C_m kH →
    ∀ edge : d n/n<1,paperDeadlineConclusion r H S ord scan walk (d n) q c B J K₀ kH F C c₇ c₈ edge

end GTAll.Service
