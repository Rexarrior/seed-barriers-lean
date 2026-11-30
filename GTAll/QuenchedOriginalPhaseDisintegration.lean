import GTAll.QuenchedPrivateScalarChar
import GTAll.QuenchedSharedGraphDisintegration
namespace GTAll.Service
open Set Finset MeasureTheory GTAll.Quenched GTAll.Marks GTAll.ERCenter GTAll.Energy GTAll.Clocks GTAll.Revealment ProbabilityTheory
open Classical
attribute [local instance 2000] frozenFourierFinEq
attribute [local instance] fourierExactMeas fourierExactDisc errorSeedSpace errorSeedDiscrete
attribute [local irreducible] seedObservableKernel fixedSeedLaw
set_option maxHeartbeats 5100000

private theorem clock_graph_disintegration {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (ν : Measure ℕ) [IsProbabilityMeasure ν] (μ : Measure Bool) [IsProbabilityMeasure μ]
    (η : Measure Ω) [IsProbabilityMeasure η] (K : ℝ)
    (Y : ∀ r : Fin n → ℕ,SimpleGraph (Ordinary r) → Bits ↥(randomEdges (univ.filter (fun v => 2≤r v))) → Ω → ℝ)
    (ym : ∀ r H b,Measurable (Y r H b)) (bound : ∀ r H b ω,‖Y r H b ω‖≤K) :
    let H (e : ReferenceInput n) := (graph e.2).induce {v | e.1 v=1}
    let D (r : Fin n → ℕ) := randomEdges (univ.filter (fun v => 2≤r v))
    let P := (Measure.pi (fun _ : Fin n => ν)).prod (Measure.pi (fun _ : Address n (Fin n) => μ))
    (∫ z,Y z.1.1 (H z.1) (fun i => z.1.2 (.inl i.val)) z.2 ∂P.prod η)=
      ∫ e,∫ ω,∫ b,Y e.1 (H e) b ω ∂Measure.pi (fun _ : ↥(D e.1) => μ) ∂η ∂P := by
  intro H D P
  let g (z : ReferenceInput n × Ω) := Y z.1.1 (H z.1) (fun i => z.1.2 (.inl i.val)) z.2
  have gm : Measurable g := (measurable_from_prod_countable (f:=fun z : Ω × ReferenceInput n => g (z.2,z.1)) (fun e => ym e.1 (H e) (fun i => e.2 (.inl i.val)))).comp measurable_swap
  have int : Integrable g (P.prod η) := (integrable_const K).mono' gm.aestronglyMeasurable (.of_forall (fun z => bound z.1.1 (H z.1) (fun i => z.1.2 (.inl i.val)) z.2))
  let B (r : Fin n → ℕ) (G : SimpleGraph (Ordinary r)) (b : Bits ↥(D r)) := ∫ ω,Y r G b ω ∂η
  have bb r G b : ‖B r G b‖≤K := (norm_integral_le_integral_norm _).trans
    ((integral_mono ((integrable_const K).mono' (ym r G b).aestronglyMeasurable (.of_forall (bound r G b))).norm
      (integrable_const K) (bound r G b)).trans_eq (by simp))
  have split := original_joint_shared_graph_integral ν μ K B bb
  change (∫ z,g z ∂P.prod η)=_
  rw [integral_prod _ int]
  change (∫ e,B e.1 (H e) (fun i => e.2 (.inl i.val)) ∂P)=_
  refine split.trans (integral_congr_ae (μ:=P) (.of_forall (fun e => ?_)))
  let Q := Measure.pi (fun _ : ↥(D e.1) => μ)
  let y (z : Bits ↥(D e.1) × Ω) := Y e.1 (H e) z.1 z.2
  have meas : Measurable y := (measurable_from_prod_countable (f:=fun z : Ω × Bits ↥(D e.1) => y (z.2,z.1)) (fun b => ym e.1 (H e) b)).comp measurable_swap
  have iy : Integrable y (Q.prod η) := (integrable_const K).mono' meas.aestronglyMeasurable (.of_forall (fun z => bound e.1 (H e) z.1 z.2))
  exact integral_integral_swap (μ:=Q) (ν:=η) (f:=fun b ω => Y e.1 (H e) b ω) iy

/-- The exact shared-environment phase MSE equals the frozen free-edge MSE on
the same original graph. The shared clock law may be continuous. -/
theorem original_seed_kernel_phase_disintegration {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} (k : Fin (n+1)) (ν : Measure ℕ) [IsProbabilityMeasure ν] (μ : Measure Bool) [IsProbabilityMeasure μ]
    (η : Measure Ω) [IsProbabilityMeasure η]
    (F : ∀ r : Fin n → ℕ,SimpleGraph (Ordinary r) → Bits ↥(randomEdges (univ.filter (fun v => 2≤r v))) → Ω → Finset (Fin n) → ℝ)
    (fm : ∀ r H b S,Measurable (fun ω => F r H b ω S)) (t : ℝ) (γ : ℂ) :
    let H (e : ReferenceInput n) := (graph e.2).induce {v | e.1 v=1}
    let D (r : Fin n → ℕ) := randomEdges (univ.filter (fun v => 2≤r v))
    let P := (Measure.pi (fun _ : Fin n => ν)).prod (Measure.pi (fun _ : Address n (Fin n) => μ))
    let X (y : (ReferenceInput n × Ω) × Finset (Fin n)) := F y.1.1.1 (H y.1.1) (fun i => y.1.1.2 (.inl i.val)) y.1.2 y.2
    let σ := fixedSeedLaw (Nat.le_of_lt_succ k.isLt)
    let Z (r : Fin n → ℕ) (G : SimpleGraph (Ordinary r)) (b : Bits ↥(D r)) (ω : Ω) :=
      ∫ S : ExactSeeds n k.val,unitPhase t 1 (F r G b ω S.val) ∂σ
    ∀ mx : Measurable X,
    (∫ z,‖charFun (seedObservableKernel k X mx z) t-γ‖^2 ∂P.prod η)=
      ∫ e,∫ ω,∫ b,‖Z e.1 (H e) b ω-γ‖^2 ∂Measure.pi (fun _ : ↥(D e.1) => μ) ∂η ∂P := by
  intro H D P X σ Z mx
  letI : IsProbabilityMeasure σ := by change IsProbabilityMeasure (fixedSeedLaw _); unfold fixedSeedLaw; infer_instance
  let A := (1+‖γ‖)^2
  let Y (r : Fin n → ℕ) (G : SimpleGraph (Ordinary r)) (b : Bits ↥(D r)) (ω : Ω) := ‖Z r G b ω-γ‖^2
  have pm (r H b S) : Measurable (fun ω => unitPhase t 1 (F r H b ω S)) := by
    unfold unitPhase
    fun_prop (disch := exact fm r H b S)
  have ym r H b : Measurable (Y r H b) := by
    have zm : Measurable (Z r H b) := by
      simp only [Z,integral_fintype _ Integrable.of_finite]
      exact Finset.measurable_sum _ (fun S _ => (pm r H b S.val).const_smul _)
    exact (zm.sub_const γ).norm.pow_const 2
  have bound r G b ω : ‖Y r G b ω‖≤A := by
    have unit : ‖Z r G b ω‖≤1 := (norm_integral_le_integral_norm _).trans_eq (by simp [unitPhase,Complex.norm_exp])
    exact (Real.norm_of_nonneg (sq_nonneg _)).le.trans
      (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le ..).trans (add_le_add_right unit _)) 2)
  let g (z : ReferenceInput n × Ω) := Y z.1.1 (H z.1) (fun i => z.1.2 (.inl i.val)) z.2
  have ge (z) : ‖charFun (seedObservableKernel k X mx z) t-γ‖^2=g z := by
    rw [shared_observable_char_exact_seed k X mx z t]
  refine (integral_congr_ae (μ:=P.prod η) (.of_forall ge)).trans ?_
  exact clock_graph_disintegration ν μ η A Y ym bound
end GTAll.Service
