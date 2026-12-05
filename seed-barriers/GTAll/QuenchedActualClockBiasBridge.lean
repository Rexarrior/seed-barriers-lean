import GTAll.QuenchedActualSeedClockMeanPrice
import GTAll.QuenchedSeedAveragedBridge
import GTAll.QuenchedFrozenOriginalFourier
namespace GTAll.Service
open Finset MeasureTheory Filter Topology Real GTAll.Quenched GTAll.Clocks GTAll.Revealment GTAll.Energy
open Classical
attribute [local instance 2000] frozenFourierFinEq
attribute [local instance] fourierExactMeas fourierExactDisc
attribute [local irreducible] physicalWord expectedMass ordinaryMass originalField
set_option maxHeartbeats 1600000

/-- The clock-conditional bias of the original seed-averaged phase against
the masked completed one is paid by precisely the per-seed physical
bridge cost used in the integrated bound. -/
theorem original_seed_mean_paid_by_physical_bridge {n k : ℕ} (kn : k≤n) (r : Fin n → ℕ)
    (H : SimpleGraph {v // r v=1}) [DecidableEq H.ConnectedComponent]
    (ord scan : Equiv.Perm (Fin n)) (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n))
    (d q c B J K₀ C_A a₀ C₀ C_m kH F t : ℝ) (h1 : d/n<1) (v : ℝ) (good : Bool) :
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
  let J' := PhysicalCell (Fin n) K (Fintype.card (Fin n))
  let P := Measure.pi (fun _ : ↥I ⊕ J' => coin p h1.le)
  let full (b : Bits (↥I⊕J')) := liftFree I (fun i => b (.inl i))
  let order' (S : ExactSeeds n k) := order S.val
  let X (S : ExactSeeds n k) (b : Bits (↥I⊕J')) (ω : Fin n → ℝ) := originalField (withDelay (M S.val) ω) (order' S) (full b) τ p α
  let D (S : ExactSeeds n k) (b : Bits (↥I⊕J')) (ω : Fin n → ℝ) :=
    let st := initial (order' S) (∅ : Finset H.ConnectedComponent)
    let word := physicalWord (withDelay (M S.val) ω) (full b) K (Fintype.card (Fin n)) st (fun i => b (.inr i))
    α*((ordinaryMass (fun i => (members (base S.val) i).card) st.seen K (wordColumns (base S.val) word) ⌊F⌋₊:ℝ)
      -expectedMass (base S.val) st.seen p ⌊F⌋₊)
  let σ := fixedSeedLaw kn
  let Z ω := ∫ S,∫ b,unitPhase t w (if m S then X S b ω else 0) ∂P ∂σ
  let R ω := ∫ S,∫ b,unitPhase t w (if m S then D S b ω else 0) ∂P ∂σ
  (∫ ω,‖Z ω-R ω‖^2 ∂clockProduct n)≤
    ∫ S,(physicalBridgeCosts r H S ord scan walk d q c B J K₀ kH F t v h1 (m S) good).1 ∂σ := by
  intro base order m p S₂ S₃ M₂ ρ ψ ℓ Δ τ cap K M I α w J' P full order' X D σ Z R
  exact actual_seed_clock_mean_phase_price kn (fun S : ExactSeeds n k => base S.val)
    order' cap K ⌊F⌋₊ τ p α t w m (coin p h1.le) (clockProduct n)
end GTAll.Service
