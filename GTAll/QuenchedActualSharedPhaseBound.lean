import GTAll.QuenchedActualFrozenPhaseIdentity
import GTAll.QuenchedActualSharedMeanCost
import GTAll.QuenchedFrozenOriginalFourier
namespace GTAll.Service
open Finset MeasureTheory Filter Topology Real GTAll.Quenched GTAll.Clocks GTAll.Revealment GTAll.Energy
open Classical
attribute [local instance 2000] frozenFourierFinEq
attribute [local instance] fourierExactMeas fourierExactDisc
attribute [local irreducible] fixedSeedLaw originalField graphModel physicalBridgeCosts wordReferenceLaw
set_option maxHeartbeats 1600000

/-- At a single observed environment, the original shared phase error is paid by frozen Fourier variance, original clock bridge cost and the squared error of the deterministic masked reference. -/
theorem actual_shared_phase_three_terms {n k : ℕ} (kn : k≤n) (r : Fin n → ℕ)
    (H : SimpleGraph {v // r v=1}) [DecidableEq H.ConnectedComponent]
    (ord scan : Equiv.Perm (Fin n)) (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n))
    (d q c B J K₀ C_A a₀ C₀ C_m kH F t : ℝ) (hp : 0<d/n) (h1 : d/n<1) (γ : ℂ) (v : ℝ) (good : Bool) :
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
  let mSharp := ∫ S : ExactSeeds n k, if m S then charFun
    (wordReferenceLaw r H S.val (fun _ => 0) ord scan walk K ⌊F⌋₊ p h1.le (α/w) : Measure ℝ) t else 1 ∂fixedSeedLaw kn
  let cost := ∫ S,(physicalBridgeCosts r H S ord scan walk d q c B J K₀ kH F t v h1 (m S) good).1 ∂fixedSeedLaw kn
  (∫ ω,∫ b,‖Z b ω-γ‖^2 ∂Q ∂clockProduct n)≤
    frozenPhaseVariance kn r H ord scan walk d q c B J K₀ C_A a₀ C₀ C_m kH F t+
      (2*cost+2*‖mSharp-γ‖^2) := by
  intro base order m p S₂ S₃ M₂ ρ ψ ℓ Δ τ cap K M I α w Q Z mSharp cost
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
  let mean (ω : Fin n → ℝ) := ∫ b,Z b ω ∂Q
  letI : IsProbabilityMeasure Q := by dsimp only [Q]; infer_instance
  have meas : Measurable mean := by
    simp only [mean,integral_fintype _ Integrable.of_finite]
    exact Finset.measurable_sum _ (fun b _ => (zm b).const_smul _)
  have mb ω : ‖mean ω‖≤1 := (norm_integral_le_integral_norm _).trans
    ((integral_mono Integrable.of_finite (integrable_const (1:ℝ)) (fun b => zb b ω)).trans_eq (by simp))
  have int (z : ℂ) : Integrable (fun ω => ‖mean ω-z‖^2) (clockProduct n) :=
    (integrable_const ((1+‖z‖)^2)).mono' ((meas.sub_const z).norm.pow_const 2).aestronglyMeasurable
      (.of_forall (fun ω => (Real.norm_of_nonneg (sq_nonneg _)).le.trans
        (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le ..).trans (add_le_add_right (mb ω) _)) 2)))
  have point (ω) : ‖mean ω-γ‖^2≤2*‖mean ω-mSharp‖^2+2*‖mSharp-γ‖^2 := by
    have tri : ‖mean ω-γ‖≤‖mean ω-mSharp‖+‖mSharp-γ‖ := norm_sub_le_norm_sub_add_norm_sub .. 
    nlinarith only [sq_nonneg (‖mean ω-mSharp‖-‖mSharp-γ‖),pow_le_pow_left₀ (norm_nonneg _) tri 2]
  have total := integral_mono (int γ) (((int mSharp).const_mul 2).add (integrable_const _)) point
  change (∫ ω,‖mean ω-γ‖^2 ∂clockProduct n)≤∫ ω,2*‖mean ω-mSharp‖^2+2*‖mSharp-γ‖^2 ∂clockProduct n at total
  rw [integral_add ((int mSharp).const_mul 2) (integrable_const _),integral_const_mul,integral_const] at total
  have pay := actual_shared_mean_to_masked_reference kn r H ord scan walk d q c B J K₀ C_A a₀ C₀ C_m kH F t hp h1 v good
  change (∫ ω,‖mean ω-mSharp‖^2 ∂clockProduct n)≤cost at pay
  rw [actual_frozen_phase_error_identity kn r H ord scan walk d q c B J K₀ C_A a₀ C₀ C_m kH F t hp h1 γ]
  apply add_le_add_left
  change (∫ ω,‖mean ω-γ‖^2 ∂clockProduct n)≤_
  simp only [measureReal_univ_eq_one,one_smul] at total
  linarith only [total,pay]
end GTAll.Service
