import GTAll.QuenchedOriginalJointScalarTail
import GTAll.QuenchedOriginalJointBridge
import GTAll.QuenchedPrintedBridgeNumerics
import GTAll.DeadlineAllClaims
import GTAll.OriginalPassingEnergyScale
namespace GTAll.Service
open Finset MeasureTheory Filter Topology Real GTAll.Quenched GTAll.Clocks GTAll.Energy GTAll.Revealment GTAll.Marks
open Classical
local instance (priority := 2000) printedBridgeFinEq {n : ℕ} : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq

/-- The two fixed-environment, fixed-passing-seed comparisons, with actual
undirected edges and original iid exponential delays. Only the reference
uses private fillers. All three probability measures and ranks are explicit. -/
noncomputable def paperPassingBridge {n k : ℕ} (r : Fin n → ℕ) (H : SimpleGraph {i // r i=1})
    [DecidableEq H.ConnectedComponent] (S : ExactSeeds n k) (ord scan : Equiv.Perm (Fin n))
    (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n)) (d q c B J K₀ kH F G C c₇ c₈ : ℝ)
    (edge : d/n<1) : Prop :=
  let M := graphModel r H S.val (fun _ => 0) (labelOrder scan) (graphWalk r H walk) n (n+1) none
  let order := graphInitial r H S.val (labelOrder ord)
  let z (i : H.ConnectedComponent) := (members M i).card
  let S₂ := ∑ i,(z i:ℝ)^2
  let S₃ := ∑ i,(z i:ℝ)^3
  let M₂ := ((univ.filter (fun i => r i=2)).card:ℝ)
  let p := d/n
  let ρ (a h : ℝ) := retainedMass (1+p*S₂) (S₂/n*a) (p^2*S₃) h
  let ψ (i : ℕ) := kH*M.slow.card/n+M₂*p^2*(ρ kH i)^2/2-i
  let ℓ := log n
  let Δ := B*n/d^4/ℓ^2
  let τ := ∑ i∈range ⌊F-J*Δ⌋₊,(ψ i)⁻¹
  let cap := ⌊(1-4/ℓ^2)*min (ρ kH F) (c*n/(q*d^3))⌋₊
  let K := ⌈K₀*n/(q*d^4)⌉₊
  let N := withCaps M cap K
  let I := randomEdges M.slow
  let U := PhysicalCell (Fin n) K (Fintype.card (Fin n))
  let P := (Measure.pi (fun _ : ↥I⊕U => coin p edge.le)).prod (clockProduct n)
  let s := initial order ∅
  let α := M₂*p^2*ρ k F
  let w := sqrt (n/(q*d^3))
  let η := C*(n+1)*exp (-c₇*n/(d^5*ℓ^10))+C*exp (-c₈*n/(d^4*ℓ^2))
  let β := 1/ℓ^2+ℓ^2/d^2
  let b (x : Bits (↥I⊕U)) := liftFree I (fun i => x (.inl i))
  let A (ω : Fin n → ℝ) := through (withDelay N ω) τ
  let X (y : Bits (↥I⊕U) × (Fin n → ℝ)) := originalField (A y.2) order (b y.1) τ p α
  let Z (y : Bits (↥I⊕U) × (Fin n → ℝ)) := α*((ordinaryMass z s.seen K (wordColumns M
    (physicalWord (A y.2) (b y.1) K (Fintype.card (Fin n)) s (fun i => y.1 (.inr i)))) ⌊F⌋₊:ℝ)-expectedMass M s.seen p ⌊F⌋₊)
  (∀ t : ℝ,(∫ y,‖unitPhase t w (X y)-unitPhase t w (Z y)‖^2 ∂P)≤t^2*G*β+4*η) ∧
    ∀ v : ℝ,0<v → P.real {y | v≤|(X y-Z y)/w|}≤G*β/v^2+η
end GTAll.Service
