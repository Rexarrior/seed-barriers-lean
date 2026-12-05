import GTAll.OriginalNormalizedPhase
import GTAll.OriginalGraphEnergyFailure

namespace GTAll.Service
open Finset MeasureTheory Real GTAll.Energy GTAll.Quenched GTAll.Clocks GTAll.Revealment
open Classical
local instance frozenSeedPhaseMeasurable {n k : ℕ} : MeasurableSpace (ExactSeeds n k) := ⊤
local instance frozenSeedPhaseDiscrete {n k : ℕ} : DiscreteMeasurableSpace (ExactSeeds n k) := ⟨fun _ => trivial⟩
local instance (priority := 2000) frozenPhaseFinEq {n : ℕ} : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq
set_option maxHeartbeats 1000000

/-- The expected edge energy at fixed labels and induced graph. Inside the
Dirichlet form, the private input is only the uniform exact-budget seed set.
The full original clock vector is integrated outside that form. -/
noncomputable def frozenPhaseEnergy {n k : ℕ} (kn : k≤n) (r : Fin n → ℕ)
    (H : SimpleGraph {v // r v=1}) [DecidableEq H.ConnectedComponent]
    (ord scan : Equiv.Perm (Fin n)) (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n))
    (d q c B J K₀ C_A a₀ C₀ C_m kH F t : ℝ) : ℝ :=
  let base (S : Finset (Fin n)) := graphModel r H S (fun _ => 0) (labelOrder scan) (graphWalk r H walk) n (n+1) none
  let order (S : Finset (Fin n)) := graphInitial r H S (labelOrder ord)
  let m : ExactSeeds n k → Bool := fun S => decide (manuscriptDeadlineMask (base S.val) (order S.val) c d q B C_A a₀ C₀ C_m kH)
  let p := d/n
  let S₂ := ∑ j : H.ConnectedComponent,((members (base ∅) j).card:ℝ)^2
  let S₃ := ∑ j : H.ConnectedComponent,((members (base ∅) j).card:ℝ)^3
  let M₂ := ((univ.filter (fun v => r v=2)).card:ℝ)
  let ρ (a h : ℝ) := retainedMass (1+p*S₂) (S₂/n*a) (p^2*S₃) h
  let ψ (i : ℕ) := kH*(base ∅).slow.card/n+M₂*p^2*(ρ kH i)^2/2-i
  let ℓ := log n
  let Δ := B*n/d^4/ℓ^2
  let τ := ∑ i∈range ⌊F-J*Δ⌋₊,(ψ i)⁻¹
  let cap := ⌊(1-4/ℓ^2)*min (ρ kH F) (c*n/(q*d^3))⌋₊
  let K := ⌈K₀*n/(q*d^4)⌉₊
  let M (S : Finset (Fin n)) := graphModel r H S (fun _ => 0) (labelOrder scan) (graphWalk r H walk) cap K (some τ)
  let I := randomEdges (M ∅).slow
  let α := M₂*p^2*ρ k F
  let w := sqrt (n/(q*d^3))
  ∫ ω,dirichlet (fun _ : ↥I => p) (fun b => ∫ S,if m S then
    unitPhase t w (originalField (withDelay (M S.val) ω) (order S.val) (liftFree I b) τ p α) else 1 ∂fixedSeedLaw kn) ∂clockProduct n

end GTAll.Service
