import GTAll.QuenchedUnrestrictedUniformBridge
import GTAll.QuenchedUnrestrictedReferenceScalar
import GTAll.QuenchedPrintedPhysicalObservable
import GTAll.QueueGraphPowerIdentities
namespace GTAll.Service
open Finset Set MeasureTheory Filter Topology Real GTAll.Quenched GTAll.Marks GTAll.Clocks GTAll.Revealment GTAll.Energy GTAll.Path GTAll.ERCenter
open Classical
attribute [local instance 2000] frozenFourierFinEq
attribute [local instance] fourierExactMeas fourierExactDisc errorSeedSpace errorSeedDiscrete
attribute [local irreducible] originalField physicalWord earlyGraphWord ordinaryMass expectedMass manuscriptDeadlineMask retainedMass
set_option maxHeartbeats 1800000

/-- Probability of error in the scalar on the full unrestricted trial at a
fixed actual observation and exact seed. The physical mask stays inside the
actual scalar; the reference is unmasked on every seed. -/
noncomputable def unrestrictedSeedTail {n k : ℕ} (r : Fin n → ℕ) (H : SimpleGraph (Ordinary r))
    [DecidableEq H.ConnectedComponent] (S : ExactSeeds n k) (ord scan : Equiv.Perm (Fin n))
    (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n)) (d q c B J K₀ C_A a₀ C₀ C_m kH F u : ℝ)
    (edge : d/n<1) : ℝ :=
  let p := d/n
  let w := sqrt (n/(q*d^3))
  let f := ⌊B*n/d^4⌋₊
  let I := randomEdges (univ.filter (fun v => 2≤r v))
  let U := PhysicalCell (Fin n) f (Fintype.card (Fin n))
  let P := (Measure.pi (fun _ : ↥I⊕U => coin p edge.le)).prod (clockProduct n)
  let a := ((univ.filter (fun i => r i=2)).card:ℝ)*p^2*
    retainedMass (1+p*ordinaryPower H 2) (ordinaryPower H 2/n*k) (p^2*ordinaryPower H 3) F/w
  let X (y : Bits (↥I⊕U) × (Fin n → ℝ)) := printedPhysicalScalar k r H ord scan walk d q c B J K₀ C_A a₀ C₀ C_m kH F (fun i => y.1 (.inl i)) y.2 S.val
  let Z (y : Bits (↥I⊕U) × (Fin n → ℝ)) := unrestrictedReferenceScalar r H S.val ord scan walk f ⌊F⌋₊ p a y.1 y.2
  P.real {y | u≤|X y-Z y|}

theorem passing_unrestricted_seed_tail {n k : ℕ} (r : Fin n → ℕ) (H : SimpleGraph (Ordinary r))
    [DecidableEq H.ConnectedComponent] (S : ExactSeeds n k) (ord scan : Equiv.Perm (Fin n))
    (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n)) (d q c B J K₀ C_A a₀ C₀ C_m kH F G C c₇ c₈ u : ℝ)
    (edge : d/n<1) (up : 0<u) :
    let M := graphModel r H S.val (fun _ => 0) (labelOrder scan) (graphWalk r H walk) n (n+1) none
    let mask := manuscriptDeadlineMask M (graphInitial r H S.val (labelOrder ord)) c d q B C_A a₀ C₀ C_m kH
    let ℓ := log n
    let β := 1/ℓ^2+ℓ^2/d^2
    let η := C*(n+1)*exp (-c₇*n/(d^5*ℓ^10))+C*exp (-c₈*n/(d^4*ℓ^2))
    mask → paperUnrestrictedScalarBridge r H S ord scan walk d q c B J K₀ kH F G C c₇ c₈ edge →
    unrestrictedSeedTail r H S ord scan walk d q c B J K₀ C_A a₀ C₀ C_m kH F u edge≤G*β/u^2+η := by
  intro M mask ℓ β η passed priced
  have cut := priced u up
  dsimp only [unrestrictedSeedTail,printedPhysicalScalar,unrestrictedReferenceScalar]
  dsimp only [mask,M] at passed
  simp only [if_pos passed]
  dsimp only at cut
  simp only [original_service_component_power] at cut ⊢
  exact cut
end GTAll.Service
