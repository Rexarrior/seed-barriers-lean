import GTAll.QuenchedOriginalPhaseDisintegration
import GTAll.QuenchedPrintedPhysicalObservable
import GTAll.QuenchedObservedCenterPair
namespace GTAll.Service
open Finset MeasureTheory Real GTAll.Quenched GTAll.Marks GTAll.ERCenter GTAll.Energy GTAll.Clocks GTAll.Revealment ProbabilityTheory
open Classical
attribute [local instance 2000] frozenFourierFinEq
attribute [local instance] fourierExactMeas fourierExactDisc errorSeedSpace errorSeedDiscrete
attribute [local irreducible] printedPhysicalScalar seedObservableKernel selectedCenter
set_option maxHeartbeats 1600000

/-- Exact original shared-graph phase MSE, on the same normalized field passed to
the terminal continuity-set criterion. -/
theorem printed_kernel_mse_equals_frozen {n : ℕ} (k : Fin (n+1)) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (μ : Measure Bool) [IsProbabilityMeasure μ] (ord scan : Equiv.Perm (Fin n))
    (walk : ∀ r : Fin n → ℕ,∀ H : SimpleGraph (Ordinary r),H.ConnectedComponent → Fin n → Equiv.Perm (Fin n))
    (d q c B J K₀ C_A a₀ C₀ C_m t : ℝ) (γ : ℂ) :
    let X := originalPrintedScalar k.val ord scan walk d q c B J K₀ C_A a₀ C₀ C_m
    let mx := original_printed_scalar_measurable k.val ord scan walk d q c B J K₀ C_A a₀ C₀ C_m
    let η := clockProduct n
    let P := (Measure.pi (fun _ : Fin n => ν)).prod (Measure.pi (fun _ : Address n (Fin n) => μ))
    let θ (e : ReferenceInput n) := selectedCenter (projectedCoefficients c d q ⟨n,e⟩) n d B
    let H (e : ReferenceInput n) := (graph e.2).induce {i | e.1 i=1}
    let D (e : ReferenceInput n) := randomEdges (univ.filter (fun i => 2≤e.1 i))
    let Z (e : ReferenceInput n) (b : Bits ↥(D e)) (ω : Fin n → ℝ) :=
      ∫ S : ExactSeeds n k.val,unitPhase t 1 (printedPhysicalScalar k.val e.1 (H e) ord scan (walk e.1 (H e))
        d q c B J K₀ C_A a₀ C₀ C_m (θ e).1 (θ e).2 b ω S.val) ∂fixedSeedLaw (Nat.le_of_lt_succ k.isLt)
    (∫ z,‖charFun (seedObservableKernel k X mx z) t-γ‖^2 ∂P.prod η)=
      ∫ e,∫ ω,∫ b,‖Z e b ω-γ‖^2 ∂Measure.pi (fun _ : ↥(D e) => μ) ∂η ∂P := by
  intro X mx η P θ H D Z
  let G (r : Fin n → ℕ) (H : SimpleGraph (Ordinary r)) :=
    let pair := observedPhysicalCenterPair c d q B ⟨r,H⟩
    printedPhysicalScalar k.val r H ord scan (walk r H) d q c B J K₀ C_A a₀ C₀ C_m pair.1 pair.2
  have fm (r H b S) : Measurable (fun ω => G r H b ω S) :=
    printed_physical_scalar_measurable k.val r H ord scan (walk r H) d q c B J K₀ C_A a₀ C₀ C_m
      (observedPhysicalCenterPair c d q B ⟨r,H⟩).1 (observedPhysicalCenterPair c d q B ⟨r,H⟩).2 b S
  have eq := original_seed_kernel_phase_disintegration k ν μ η G fm t γ
  exact eq mx
end GTAll.Service
