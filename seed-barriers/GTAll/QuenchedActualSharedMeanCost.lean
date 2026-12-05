import GTAll.QuenchedActualClockBiasBridge
import GTAll.QuenchedSeedFillerExchange
import GTAll.QuenchedMaskedReferenceMean
import GTAll.QuenchedSeedAveragedBridge
import GTAll.QuenchedFrozenOriginalFourier
namespace GTAll.Service
open Finset MeasureTheory Filter Topology Real GTAll.Quenched GTAll.Clocks GTAll.Revealment GTAll.Energy
open Classical
attribute [local instance 2000] frozenFourierFinEq
attribute [local instance] fourierExactMeas fourierExactDisc
attribute [local irreducible] physicalWord expectedMass ordinaryMass originalField fixedSeedLaw manuscriptDeadlineMask wordReferenceLaw
set_option maxHeartbeats 1600000

/-- The clock-conditional bias of the original seed-averaged phase against
the masked completed one is paid by precisely the per-seed physical
bridge cost used in the integrated bound. -/
theorem actual_shared_mean_to_masked_reference {n k : ℕ} (kn : k≤n) (r : Fin n → ℕ)
    (H : SimpleGraph {v // r v=1}) [DecidableEq H.ConnectedComponent]
    (ord scan : Equiv.Perm (Fin n)) (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n))
    (d q c B J K₀ C_A a₀ C₀ C_m kH F t : ℝ) (hp : 0<d/n) (h1 : d/n<1) (v : ℝ) (good : Bool) :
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
  let _Z ω := ∫ S,∫ b,unitPhase t w (if m S then X S b ω else 0) ∂P ∂σ
  let _R ω := ∫ S,∫ b,unitPhase t w (if m S then D S b ω else 0) ∂P ∂σ
  let Q := cube (fun _ : ↥I => p) (fun _ => ⟨hp,h1⟩)
  let phase (S : ExactSeeds n k) (b : Bits ↥I) (ω : Fin n → ℝ) := if m S then
    unitPhase t w (originalField (withDelay (M S.val) ω) (order S.val) (liftFree I b) τ p α) else 1
  let mSharp := ∫ S : ExactSeeds n k, if m S then charFun
    (wordReferenceLaw r H S.val (fun _ => 0) ord scan walk K ⌊F⌋₊ p h1.le (α/w) : Measure ℝ) t else 1 ∂σ
  (∫ ω,‖(∫ b,∫ S,phase S b ω ∂σ ∂Q)-mSharp‖^2 ∂clockProduct n)≤
    ∫ S,(physicalBridgeCosts r H S ord scan walk d q c B J K₀ kH F t v h1 (m S) good).1 ∂σ := by
  intro base order m p S₂ S₃ M₂ ρ ψ ℓ Δ τ cap K M I α w J' P full order' X D σ Z R Q phase mSharp
  letI : IsProbabilityMeasure σ := by change IsProbabilityMeasure (fixedSeedLaw kn); unfold fixedSeedLaw; infer_instance
  have z (ω) : Z ω=∫ b,∫ S,phase S b ω ∂σ ∂Q := by
    refine Eq.trans ?_ (finite_phase_seed_filler_exchange (U:=J') σ (coin p h1.le) (fun S b => phase S b ω))
    apply integral_congr_ae
    refine .of_forall (fun S => ?_)
    apply integral_congr_ae
    refine .of_forall (fun x => ?_)
    cases h : m S <;> simp only [h,Bool.false_eq_true,if_false,if_true,phase,unitPhase,mul_zero,zero_div,Complex.ofReal_zero,zero_mul,Complex.exp_zero,X,order',full]
  have identical (ω) : R ω=mSharp := by
    have row := (masked_capped_reference_frozen_mean kn r H ord scan walk cap K ⌊F⌋₊ τ (α/w) p t h1.le m true (fun _ _ => rfl)).1 ω
    refine Eq.trans ?_ row
    apply integral_congr_ae
    refine .of_forall (fun S => ?_)
    apply integral_congr_ae
    refine .of_forall (fun x => ?_)
    cases h : m S with
    | false => simp only [h,Bool.false_eq_true,if_false,unitPhase,mul_zero,zero_div]
    | true =>
      simp only [h,if_true]
      let st := initial (order S.val) (∅ : Finset H.ConnectedComponent)
      let word := physicalWord (withDelay (M S.val) ω) (full x) K (Fintype.card (Fin n)) st (fun i => x (.inr i))
      let val := (ordinaryMass (fun i => (members (base S.val) i).card) st.seen K (wordColumns (base S.val) word) ⌊F⌋₊:ℝ)-expectedMass (base S.val) st.seen p ⌊F⌋₊
      change unitPhase t w (α*val)=unitPhase t 1 ((α/w)*val)
      simp only [unitPhase,div_one,show t*(α*val)/w=t*(α/w*val) by ring]
  have cost := original_seed_mean_paid_by_physical_bridge kn r H ord scan walk d q c B J K₀ C_A a₀ C₀ C_m kH F t h1 v good
  change (∫ ω,‖Z ω-R ω‖^2 ∂clockProduct n)≤_ at cost
  simpa only [z,identical] using cost
end GTAll.Service
