import GTAll.QuenchedClockIntegratedPhaseIdentity
import GTAll.QuenchedFrozenOriginalFourier
namespace GTAll.Service
open Finset MeasureTheory Filter Topology Real GTAll.Quenched GTAll.Clocks GTAll.Revealment GTAll.Energy
open Classical
attribute [local instance 2000] frozenFourierFinEq
attribute [local instance] fourierExactMeas fourierExactDisc
attribute [local irreducible] fixedSeedLaw originalField graphModel
set_option maxHeartbeats 1600000

/-- The actual seed-averaged conditional phase at the paper's two caps and
deadline has exactly the frozen Fourier variance plus the squared error of
its conditional mean. The graph bits are drawn once for all exact seeds. -/
theorem actual_frozen_phase_error_identity {n k : ℕ} (kn : k≤n) (r : Fin n → ℕ)
    (H : SimpleGraph {v // r v=1}) [DecidableEq H.ConnectedComponent]
    (ord scan : Equiv.Perm (Fin n)) (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n))
    (d q c B J K₀ C_A a₀ C₀ C_m kH F t : ℝ) (hp : 0<d/n) (h1 : d/n<1) (γ : ℂ) :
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
  let Q := cube (fun _ : ↥I => p) (fun _ => ⟨hp,h1⟩)
  let Z (b : Bits ↥I) (ω : Fin n → ℝ) := ∫ S,if m S then
    unitPhase t w (originalField (withDelay (M S.val) ω) (order S.val) (liftFree I b) τ p α) else 1 ∂fixedSeedLaw kn
  (∫ ω,∫ b,‖Z b ω-γ‖^2 ∂Q ∂clockProduct n)=
    frozenPhaseVariance kn r H ord scan walk d q c B J K₀ C_A a₀ C₀ C_m kH F t+
      (∫ ω,‖(∫ b,Z b ω ∂Q)-γ‖^2 ∂clockProduct n) := by
  intro base order m p S₂ S₃ M₂ ρ ψ ℓ Δ τ cap K M I α w Q Z
  let σ := fixedSeedLaw kn
  letI : IsProbabilityMeasure σ := by change IsProbabilityMeasure (fixedSeedLaw kn); unfold fixedSeedLaw; infer_instance
  let φ (S : ExactSeeds n k) (b : Bits ↥I) (ω : Fin n → ℝ) := if m S then
    unitPhase t w (originalField (withDelay (M S.val) ω) (order S.val) (liftFree I b) τ p α) else 1
  have pm (S b) : Measurable (φ S b) := by
    cases h : m S with
    | false => simp only [φ,h,Bool.false_eq_true,if_false,measurable_const]
    | true =>
      simpa only [φ,h,if_true] using (measurable_phase_field (M S.val) (fun v (ω : Fin n → ℝ) => ω v)
        (fun v => measurable_pi_apply v) (order S.val) (liftFree I b) τ p α t w)
  have zm b : Measurable (Z b) := by
    change Measurable (fun ω => ∫ S,φ S b ω ∂σ)
    simp only [integral_fintype _ Integrable.of_finite]
    exact Finset.measurable_sum _ (fun S _ => (pm S b).const_smul _)
  have zb b ω : ‖Z b ω‖≤1 := by
    change ‖∫ S,φ S b ω ∂σ‖≤1
    apply (norm_integral_le_integral_norm _).trans
    apply (integral_mono Integrable.of_finite (integrable_const (1:ℝ)) (fun S => ?_)).trans_eq (by simp)
    cases h : m S <;> simp [φ,h,unitPhase,Complex.norm_exp]
  exact shared_clock_cube_phase_identity (fun _ : ↥I => p) (fun _ => ⟨hp,h1⟩) (clockProduct n) Z zm zb γ
end GTAll.Service
