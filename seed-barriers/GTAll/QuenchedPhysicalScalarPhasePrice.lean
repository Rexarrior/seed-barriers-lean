import GTAll.QuenchedActualSharedPhaseBound
import GTAll.QuenchedPrintedPhysicalObservable
import GTAll.QuenchedPrivateScalarChar
import GTAll.QueueGraphPowerIdentities
namespace GTAll.Service
open Finset MeasureTheory Filter Topology Real GTAll.Quenched GTAll.Clocks GTAll.Revealment GTAll.Energy GTAll.Marks
open Classical
attribute [local instance 2000] frozenFourierFinEq
attribute [local instance] fourierExactMeas fourierExactDisc
attribute [local irreducible] graphInitial graphWalk originalField frozenPhaseVariance physicalBridgeCosts wordReferenceLaw fixedSeedLaw retainedMass
set_option maxHeartbeats 1800000

/-- The finite phase bound stated for the normalized scalar, with all
component powers written in the empirical induced-graph presentation. -/
theorem actual_normalized_scalar_phase_price {n k : ℕ} (kn : k≤n) (r : Fin n → ℕ)
    (H : SimpleGraph {v // r v=1}) [DecidableEq H.ConnectedComponent]
    (ord scan : Equiv.Perm (Fin n)) (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n))
    (d q c B J K₀ C_A a₀ C₀ C_m kH F t : ℝ) (hp : 0<d/n) (h1 : d/n<1) (γ : ℂ) (v : ℝ) (good : Bool) :
  let p := d/n
  let w := sqrt (n/(q*d^3))
  let I := randomEdges (univ.filter (fun v => 2≤r v))
  let Q := Measure.pi (fun _ : ↥I => coin p h1.le)
  let K := ⌈K₀*n/(q*d^4)⌉₊
  let σ := fixedSeedLaw kn
  let pass (S : ExactSeeds n k) := decide (manuscriptDeadlineMask
    (graphModel r H S.val (fun _ => 0) (labelOrder scan) (graphWalk r H walk) n (n+1) none)
    (graphInitial r H S.val (labelOrder ord)) c d q B C_A a₀ C₀ C_m kH)
  let a := ((univ.filter (fun i => r i=2)).card:ℝ)*p^2*
    retainedMass (1+p*ordinaryPower H 2) (ordinaryPower H 2/n*k) (p^2*ordinaryPower H 3) F/w
  let m := ∫ S : ExactSeeds n k,if pass S then charFun (wordReferenceLaw r H S.val (fun _ => 0) ord scan walk K ⌊F⌋₊ p h1.le a : Measure ℝ) t else 1 ∂σ
  let cost := ∫ S,(physicalBridgeCosts r H S ord scan walk d q c B J K₀ kH F t v h1 (pass S) good).1 ∂σ
  let Z (b : Bits ↥I) (ω : Fin n → ℝ) := ∫ S : ExactSeeds n k,unitPhase t 1
    (printedPhysicalScalar k r H ord scan walk d q c B J K₀ C_A a₀ C₀ C_m kH F b ω S.val) ∂σ
  (∫ ω,∫ b,‖Z b ω-γ‖^2 ∂Q ∂clockProduct n)≤
    frozenPhaseVariance kn r H ord scan walk d q c B J K₀ C_A a₀ C₀ C_m kH F t+(2*cost+2*‖m-γ‖^2) := by
  intro p w I Q K σ pass a m cost Z
  have row := actual_shared_phase_three_terms kn r H ord scan walk d q c B J K₀ C_A a₀ C₀ C_m kH F t hp h1 γ v good
  let base := graphModel r H (∅ : Finset (Fin n)) (fun _ => 0) (labelOrder scan) (graphWalk r H walk) n (n+1) none
  have sumPow (j : ℕ) : (∑ i : H.ConnectedComponent,((members base i).card:ℝ)^j)=ordinaryPower H j :=
    original_service_component_power r H ∅ (fun _ => 0) (labelOrder scan) (graphWalk r H walk) n (n+1) j
  dsimp only at row
  dsimp only [Z,printedPhysicalScalar,m,a,cost,pass,p,w,K,σ]
  simp only [phase_of_normalized_mask,decide_eq_true_eq] at row ⊢
  simp only [base] at sumPow
  simp only [sumPow] at row ⊢
  exact row
end GTAll.Service
