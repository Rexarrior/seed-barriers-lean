import GTAll.QuenchedTrueTrialSignDisintegration
import GTAll.QuenchedPrintedTrialComparison
import GTAll.QuenchedProjectedClockTail
import GTAll.QuenchedPrintedEventClockMeasurability
import GTAll.QuenchedThreeClockPrices
import GTAll.QuenchedObservedCenterPair
namespace GTAll.Service
open Finset Set MeasureTheory Real GTAll.Quenched GTAll.Marks GTAll.ERCenter GTAll.Clocks GTAll.Revealment
open Classical
open scoped symmDiff
attribute [local instance 2000] wordProbabilityEq
attribute [local instance] errorSeedSpace errorSeedDiscrete
attribute [local irreducible] printedPhysicalScalar selectedCenter closure graphFromObservation
set_option maxHeartbeats 2600000

/-- Actual one-trial terminal disagreement at a deterministic budget. All
three prices refer to the same graph, seed set and original exponential clock
law. The frozen word alone uses auxiliary filler. -/
theorem original_trial_three_integrated_prices {n : ℕ} (k : Fin (n+1)) (target : ℕ) (x : ℝ)
    (ν : Measure ℕ) [IsProbabilityMeasure ν] (μ : Measure Bool) [IsProbabilityMeasure μ] (pos : ∀ᵐ j ∂ν,0<j)
    (ord scan : Equiv.Perm (Fin n))
    (walk : ∀ r : Fin n → ℕ,∀ H : SimpleGraph (Ordinary r),H.ConnectedComponent → Fin n → Equiv.Perm (Fin n))
    (d q c B J K₀ C_A a₀ C₀ C_m u : ℝ) :
    let P := (Measure.pi (fun _ : Fin n => ν)).prod (Measure.pi (fun _ : Address n (Fin n) => μ))
    let η := clockProduct n
    let σ := seeds (V:=Fin n) k.val (by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ k.isLt)
    let T := {z : (ReferenceInput n × (Fin n → ℝ)) × Finset (Fin n) | target≤(closure (graph z.1.1.2) z.1.1.1 z.2).card}
    let X := originalPrintedScalar k.val ord scan walk d q c B J K₀ C_A a₀ C₀ C_m
    let o (ω : Fin n → ℝ) (r : Fin n → ℕ) (H : SimpleGraph (Ordinary r)) : EarlyServiceOrders r H := ⟨ω,ord,scan,walk r H⟩
    let z (e : ReferenceInput n) := ((k.val:ℝ)-(selectedCenter (projectedCoefficients c d q ⟨n,e⟩) n d B).1)/sqrt (n/(q*d^3))
    let U (e : ReferenceInput n) (ω : Fin n → ℝ) := printedTapeDisagreement e k d q c B (o ω) μ target
    let V (e : ReferenceInput n) := projectedClockScalarTail e k μ ord scan walk d q c B J K₀ C_A a₀ C₀ C_m u
    let W (e : ReferenceInput n) (ω : Fin n → ℝ) := printedTapeTest e k d q c B (o ω) μ {s | |z e+s|≤|z e-x|+u}
    ((P.prod η).prod σ).real (T ∆ (X ⁻¹' Ioi (-x)))≤
      (∫ ω,∫ e,U e ω ∂P ∂η)+(∫ ω,∫ e,V e ω ∂P ∂η)+(∫ ω,∫ e,W e ω ∂P ∂η) := by
  intro P η σ T X o z U V W
  haveI : IsProbabilityMeasure P := by
    constructor
    rw [←Set.univ_prod_univ,Measure.prod_prod]
    simp only [Measure.pi_univ,measure_univ,Finset.prod_const_one,mul_one]
  haveI : IsProbabilityMeasure η := by dsimp only [η]; infer_instance
  let H (e : ReferenceInput n) := (graph e.2).induce {i | e.1 i=1}
  let D (r : Fin n → ℕ) := randomEdges (univ.filter (fun i => 2≤r i))
  let F (r : Fin n → ℕ) (G : SimpleGraph (Ordinary r)) :=
    let θ := observedPhysicalCenterPair c d q B ⟨r,G⟩
    printedPhysicalScalar k.val r G ord scan (walk r G) d q c B J K₀ C_A a₀ C₀ C_m θ.1 θ.2
  have fm r G b S : Measurable (fun ω => F r G b ω S) :=
    printed_physical_scalar_measurable k.val r G ord scan (walk r G) d q c B J K₀ C_A a₀ C₀ C_m _ _ b S
  let loss (e : ReferenceInput n) (ω : Fin n → ℝ) := (σ.prod (Measure.pi (fun _ : ↥(D e.1) => μ))).real
    ({y | target≤(closure (graphFromObservation e.1 (H e) y.2) e.1 y.1).card} ∆ {y | -x<F e.1 (H e) y.2 ω y.1})
  have join := true_terminal_sign_disintegration k target x ν μ η pos F fm
  have actual : ((P.prod η).prod σ).real (T ∆ (X ⁻¹' Ioi (-x)))=∫ ω,∫ e,loss e ω ∂P ∂η := by
    have same : X ⁻¹' Ioi (-x)={z : (ReferenceInput n × (Fin n → ℝ)) × Finset (Fin n) | -x<F z.1.1.1 (H z.1.1) (fun i => z.1.1.2 (.inl i.val)) z.1.2 z.2} := by
      ext z
      rfl
    rw [same]
    dsimp only at join
    simpa only [T,P,σ,loss,H,D,fin_closure_canonical] using join
  rw [actual]
  have gate e := projected_clock_tail_disintegration e k μ ord scan walk d q c B J K₀ C_A a₀ C₀ C_m u
  have um e : Measurable (U e) := by
    dsimp only [U,printedTapeDisagreement,o]
    exact terminal_reference_disagreement_clock_measurable ..
  have wm e : Measurable (W e) := by
    dsimp only [W,printedTapeTest,o]
    apply reference_test_clock_measurable
    exact measurableSet_le (measurable_const.add measurable_id).abs measurable_const
  apply integrate_three_observed_clock_prices P η loss U V W um (fun e => (gate e).1) wm
    (fun _ _ => ⟨measureReal_nonneg,measureReal_le_one⟩) (fun e => (gate e).2.1)
    (fun _ _ => ⟨measureReal_nonneg,measureReal_le_one⟩) (fun _ _ => measureReal_nonneg)
  intro e ω
  let p := μ.real {true}
  have eq : μ=coin p measureReal_le_one := by
    have tru := coin_atom p (measureReal_nonneg (μ:=μ)) measureReal_le_one true
    apply ext_iff_measureReal_singleton.mpr
    intro i
    cases i with
    | true => exact tru.symm
    | false =>
      rw [show ({false}:Set Bool)=({true}:Set Bool)ᶜ by ext v; cases v <;> simp]
      simp only [measureReal_compl MeasurableSet.of_discrete,measureReal_univ_eq_one,tru,p,weight,if_true]
  have cost := original_frozen_trial_comparison e k μ ord scan walk d q c B J K₀ C_A a₀ C₀ C_m u x target ω
  dsimp only [loss,F]
  conv_lhs => rw [eq]
  exact cost
end GTAll.Service
