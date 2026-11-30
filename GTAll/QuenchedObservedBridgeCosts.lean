import GTAll.QuenchedSeedAveragedBridge
import GTAll.ObservedComponentPresentations
namespace GTAll.Service
open Finset MeasureTheory Filter Topology Real GTAll.Quenched GTAll.Clocks GTAll.Energy GTAll.Marks
open Classical
attribute [local instance 2000] maskedBridgeFinEq
attribute [local instance] seedBridgeMeas seedBridgeDisc
set_option maxHeartbeats 1100000

/-- At a single observed environment, compute in order the phase loss,
reference tail and private mask-failure probability. All three use the same
exact seed law, projected center, common deadline and physical clock law. -/
noncomputable def observedBridgeCosts {n : ℕ} (z : ReferenceInput n)
    (budget : ∀ r : Fin n → ℕ,SimpleGraph (Ordinary r) → ℕ) (kn : ∀ r H,budget r H≤n)
    (ord scan : Equiv.Perm (Fin n)) (walk : ∀ r : Fin n → ℕ,∀ H : SimpleGraph (Ordinary r),
      H.ConnectedComponent → Fin n → Equiv.Perm (Fin n))
    (c d q A B J K₀ a₀ C₀ C_m t v : ℝ) (edge : d/n<1) : ℝ×ℝ×ℝ :=
  let r := z.1
  let H := (graph z.2).induce {i | r i=1}
  let k := budget r H
  let e : EnvironmentPoint := ⟨n,z⟩
  let θ := selectedCenter (projectedCoefficients c d q e) n d B
  let D := 4*(A+1)/(c/2)^2
  let M (S : ExactSeeds n k) := graphModel r H S.val (fun _ => 0) (labelOrder scan) (graphWalk r H (walk r H)) n (n+1) none
  let ordS (S : ExactSeeds n k) := graphInitial r H S.val (labelOrder ord)
  let mask (S : ExactSeeds n k) := decide (manuscriptDeadlineMask (M S) (ordS S) c d q B D a₀ C₀ C_m θ.1)
  let pass := decide (referenceGoodEvent c A d q e)
  let loss (S : ExactSeeds n k) := physicalBridgeCosts r H S ord scan (walk r H) d q c B J K₀ θ.1 θ.2 t v edge (mask S) pass
  let σ := fixedSeedLaw (kn r H)
  (∫ S,(loss S).1 ∂σ,∫ S,(loss S).2 ∂σ,σ.real {S | mask S=false})

theorem observed_bridge_costs_nonnegative {n : ℕ} (z : ReferenceInput n)
    (budget : ∀ r : Fin n → ℕ,SimpleGraph (Ordinary r) → ℕ) (kn : ∀ r H,budget r H≤n)
    (ord scan : Equiv.Perm (Fin n)) (walk : ∀ r : Fin n → ℕ,∀ H : SimpleGraph (Ordinary r),
      H.ConnectedComponent → Fin n → Equiv.Perm (Fin n))
    (c d q A B J K₀ a₀ C₀ C_m t v : ℝ) (edge : d/n<1) :
    let f := observedBridgeCosts z budget kn ord scan walk c d q A B J K₀ a₀ C₀ C_m t v edge
    0≤f.1 ∧ 0≤f.2.1 ∧ 0≤f.2.2 ∧ f.2.2≤1 := by
  haveI {k : ℕ} (valid : k≤n) : IsProbabilityMeasure (fixedSeedLaw valid) := by unfold fixedSeedLaw; infer_instance
  intro f
  exact ⟨integral_nonneg (fun _ => integral_nonneg (fun _ => sq_nonneg _)),
    integral_nonneg (fun _ => measureReal_nonneg),measureReal_nonneg,measureReal_le_one⟩

set_option maxHeartbeats 1200000
attribute [local irreducible] physicalBridgeCosts paperPassingBridge selectedCenter projectedCoefficients manuscriptDeadlineMask graphModel graphInitial graphWalk referenceGoodEvent fixedSeedLaw

private noncomputable def bridgeAbstractComponents {n : ℕ} (r : Fin n → ℕ)
    (H : SimpleGraph (Ordinary r)) : Fintype H.ConnectedComponent := inferInstance

/-- Pointwise original-environment bridge, including the case that the
reference gate fails or every private seed fails. -/
theorem observed_bridge_from_passing {n : ℕ} (z : ReferenceInput n)
    (budget : ∀ r : Fin n → ℕ,SimpleGraph (Ordinary r) → ℕ) (kn : ∀ r H,budget r H≤n)
    (ord scan : Equiv.Perm (Fin n)) (walk : ∀ r : Fin n → ℕ,∀ H : SimpleGraph (Ordinary r),
      H.ConnectedComponent → Fin n → Equiv.Perm (Fin n))
    (c d q A B J K₀ a₀ C₀ C_m t v G C c₇ c₈ : ℝ) (edge : d/n<1) (dp : 0<d) (np : 0<(n:ℝ))
    (gp : 0≤G) (cp : 0≤C) (vp : 0<v) :
    let r := z.1
    let H := (graph z.2).induce {i | r i=1}
    let k := budget r H
    let e : EnvironmentPoint := ⟨n,z⟩
    let θ := selectedCenter (projectedCoefficients c d q e) n d B
    let D := 4*(A+1)/(c/2)^2
    let M (S : ExactSeeds n k) := graphModel r H S.val (fun _ => 0) (labelOrder scan) (graphWalk r H (walk r H)) n (n+1) none
    let ordS (S : ExactSeeds n k) := graphInitial r H S.val (labelOrder ord)
    let mask (S : ExactSeeds n k) := manuscriptDeadlineMask (M S) (ordS S) c d q B D a₀ C₀ C_m θ.1
    (∀ S,mask S → paperPassingBridge r H S ord scan (walk r H) d q c B J K₀ θ.1 θ.2 G C c₇ c₈ edge) →
    let f := observedBridgeCosts z budget kn ord scan walk c d q A B J K₀ a₀ C₀ C_m t v edge
    let ℓ := log n
    let β := 1/ℓ^2+ℓ^2/d^2
    let η := C*(n+1)*exp (-c₇*n/(d^5*ℓ^10))+C*exp (-c₈*n/(d^4*ℓ^2))
    f.1≤t^2*G*β+4*η ∧ f.2.1≤G*β/v^2+η+f.2.2 := by
  intro r H k e θ D M ordS mask passed
  have valid (S : ExactSeeds n k) (yes : decide (mask S)=true) : decide (referenceGoodEvent c A d q e)=true := by
    have hm : mask S := of_decide_eq_true (p:=mask S) yes
    apply decide_eq_true
    have gate := @original_mask_implies_reference_environment d n k r H (inferInstance : DecidableEq H.ConnectedComponent) z.2 rfl dp np c q A B a₀ C₀ C_m θ.1 S ord scan (walk r H)
    dsimp only [mask,M,ordS,D] at hm
    apply gate
    exact (observed_mask_presentation r H inferInstance (bridgeAbstractComponents r H)
      inferInstance inferInstance S.val ord scan (walk r H) c d q B _ a₀ C₀ C_m θ.1).mp hm
  have bounded := physical_bridge_seed_average (kn r H) r H ord scan (walk r H) d q c B J K₀ θ.1 θ.2 G C c₇ c₈ t v edge
    (fun S => decide (mask S)) (decide (referenceGoodEvent c A d q e))
    valid gp cp vp (fun S yes => passed S (of_decide_eq_true (p:=mask S) yes))
  exact bounded
end GTAll.Service
