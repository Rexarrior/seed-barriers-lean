import GTAll.QuenchedPhysicalScalarPhasePrice
import GTAll.QuenchedObservedBridgeCosts
import GTAll.QuenchedMaskPresentationEquality
import GTAll.ReferenceProjectedInputs
namespace GTAll.Service
open Finset MeasureTheory Real GTAll.Quenched GTAll.Marks GTAll.ERCenter GTAll.Energy GTAll.Clocks GTAll.Revealment ProbabilityTheory
open Classical
attribute [local instance 2000] frozenFourierFinEq
attribute [local instance] fourierExactMeas fourierExactDisc
attribute [local irreducible] printedPhysicalScalar selectedCenter projectedCoefficients wordReferenceLaw fixedSeedLaw physicalBridgeCosts retainedMass graphModel graphInitial graphWalk manuscriptDeadlineMask frozenPhaseVariance
set_option maxHeartbeats 1400000

/-- Squared error of the normalized actual scalar conditional on the graph
of threshold-one vertices. The order of aggregation holds the original
undirected free edges and numerical clocks shared by all private seed sets. -/
noncomputable def observedPhysicalPhaseError {n : ℕ} (k : Fin (n+1)) (e : ReferenceInput n)
    (μ : Measure Bool) (ord scan : Equiv.Perm (Fin n))
    (walk : ∀ r : Fin n → ℕ,∀ H : SimpleGraph (Ordinary r),H.ConnectedComponent → Fin n → Equiv.Perm (Fin n))
    (d q c B J K₀ C_A a₀ C₀ C_m t : ℝ) (γ : ℂ) : ℝ :=
  let H := (graph e.2).induce {i | e.1 i=1}
  let θ := selectedCenter (projectedCoefficients c d q ⟨n,e⟩) n d B
  let D := randomEdges (univ.filter (fun i => 2≤e.1 i))
  let Q := Measure.pi (fun _ : ↥D => μ)
  let Z (b : Bits ↥D) (ω : Fin n → ℝ) := ∫ S : ExactSeeds n k.val,unitPhase t 1
    (printedPhysicalScalar k.val e.1 H ord scan (walk e.1 H) d q c B J K₀ C_A a₀ C₀ C_m θ.1 θ.2 b ω S.val)
    ∂fixedSeedLaw (Nat.le_of_lt_succ k.isLt)
  ∫ ω,∫ b,‖Z b ω-γ‖^2 ∂Q ∂clockProduct n

noncomputable def observedProjectedReferenceMean {n : ℕ} (k : Fin (n+1)) (e : ReferenceInput n)
    (μ : Measure Bool) [IsProbabilityMeasure μ] (ord scan : Equiv.Perm (Fin n))
    (walk : ∀ r : Fin n → ℕ,∀ H : SimpleGraph (Ordinary r),H.ConnectedComponent → Fin n → Equiv.Perm (Fin n))
    (d q c B K₀ C_A a₀ C₀ C_m t : ℝ) : ℂ :=
  let H := (graph e.2).induce {i | e.1 i=1}
  let v := projectedCoefficients c d q ⟨n,e⟩
  let θ := selectedCenter v n d B
  let w := sqrt (n/(q*d^3))
  let p := d/n
  let a := v.secondCount*p^2*retainedMass (1+p*v.susceptibility) (v.susceptibility/n*k.val) (p^2*v.third) θ.2/w
  let K := ⌈K₀*n/(q*d^4)⌉₊
  let pass (S : ExactSeeds n k.val) := decide (manuscriptDeadlineMask
    (graphModel e.1 H S.val (fun _ => 0) (labelOrder scan) (graphWalk e.1 H (walk e.1 H)) n (n+1) none)
    (graphInitial e.1 H S.val (labelOrder ord)) c d q B C_A a₀ C₀ C_m θ.1)
  ∫ S : ExactSeeds n k.val,if pass S then charFun (wordReferenceLaw e.1 H S.val (fun _ => 0)
    ord scan (walk e.1 H) K ⌊θ.2⌋₊ (μ.real {true}) measureReal_le_one a : Measure ℝ) t else 1
    ∂fixedSeedLaw (Nat.le_of_lt_succ k.isLt)

private theorem coin_from_observed_atom (μ : Measure Bool) [IsProbabilityMeasure μ] {p : ℝ}
    (pp : 0≤p) (p1 : p≤1) (atom : μ.real {true}=p) : μ=coin p p1 := by
  have t := atom.trans (coin_atom p pp p1 true).symm
  apply ext_iff_measureReal_singleton.mpr
  intro v
  cases v with
  | true => exact t
  | false =>
    rw [show ({false}:Set Bool)=({true}:Set Bool)ᶜ by ext v; cases v <;> simp]
    simp only [measureReal_compl MeasurableSet.of_discrete,measureReal_univ_eq_one,t]

/-- On the actual coefficient projection gate every term agrees with the
variance, Jensen cost and masked characteristic of the asymptotic results. -/
theorem observed_physical_phase_error_prices {n : ℕ} (k : Fin (n+1)) (e : ReferenceInput n)
    (μ : Measure Bool) [IsProbabilityMeasure μ] (ord scan : Equiv.Perm (Fin n))
    (walk : ∀ r : Fin n → ℕ,∀ H : SimpleGraph (Ordinary r),H.ConnectedComponent → Fin n → Equiv.Perm (Fin n))
    (d q c B J K₀ A a₀ C₀ C_m t : ℝ) (γ : ℂ) (hp : 0<d/n) (edge : d/n<1) (atom : μ.real {true}=d/n)
    (ok : projectedCoefficients c d q ⟨n,e⟩=empiricalCoefficients ⟨n,e⟩) :
    let H := (graph e.2).induce {i | e.1 i=1}
    let θ := selectedCenter (projectedCoefficients c d q ⟨n,e⟩) n d B
    let Δ := 4*(A+1)/(c/2)^2
    let kn := Nat.le_of_lt_succ k.isLt
    let err := observedPhysicalPhaseError k e μ ord scan walk d q c B J K₀ Δ a₀ C₀ C_m t γ
    let v := frozenPhaseVariance kn e.1 H ord scan (walk e.1 H) d q c B J K₀ Δ a₀ C₀ C_m θ.1 θ.2 t
    let cost := (observedBridgeCosts e (fun _ _ => k.val) (fun _ _ => kn) ord scan walk c d q A B J K₀ a₀ C₀ C_m t 1 edge).1
    let m := observedProjectedReferenceMean k e μ ord scan walk d q c B K₀ Δ a₀ C₀ C_m t
    err≤v+(2*cost+2*‖m-γ‖^2) := by
  intro H θ Δ kn err v cost m
  have physical := actual_normalized_scalar_phase_price kn e.1 H ord scan (walk e.1 H) d q c B J K₀ Δ a₀ C₀ C_m θ.1 θ.2 t hp edge γ 1 (decide (referenceGoodEvent c A d q ⟨n,e⟩))
  have co₂ := congrArg ReferenceCoefficients.secondCount ok
  have coS := congrArg ReferenceCoefficients.susceptibility ok
  have co₃ := congrArg ReferenceCoefficients.third ok
  dsimp only [err,v,cost,m,observedPhysicalPhaseError,observedProjectedReferenceMean,observedBridgeCosts]
  have rawlaw := coin_from_observed_atom μ hp.le edge.le atom
  conv_lhs => rw [rawlaw]
  simp only [atom,co₂,coS,co₃,empiricalCoefficients,empiricalAtom,empiricalPower]
  dsimp only at physical
  simp only [graph_initial_canonical,graph_walk_canonical,deadline_mask_canonical,decide_eq_true_eq] at physical ⊢
  exact physical
end GTAll.Service
