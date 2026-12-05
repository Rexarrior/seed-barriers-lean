import GTAll.QuenchedPhysicalSeedKernel
import GTAll.ReferenceEnvironmentData
import GTAll.QuenchedSharedKernelContinuity
import GTAll.QuenchedOriginalL2SignTransfer
namespace GTAll.ERCenter
open Filter Topology Set MeasureTheory ProbabilityTheory GTAll.Quenched GTAll.Marks GTAll.Clocks
open scoped symmDiff
set_option maxHeartbeats 1600000
attribute [local irreducible] referenceEnvironmentLaw seedObservableKernel
attribute [local instance] errorSeedSpace errorSeedDiscrete

/-- Direct reduction of the claimed L² error for the actual graph. The
two inputs concern a measurable surrogate on the same original trial:
the mean-square conditional phases and a
vanishing probability of unequal terminal and surrogate indicators.
The surrogate may share all numerical clocks. -/
theorem original_terminal_from_shared_observable (k : ∀ n,Fin (n+1)) (h : ℕ → ℕ)
    (ν : ℕ → Measure ℕ) (μ : ℕ → Measure Bool) [∀ n,IsProbabilityMeasure (ν n)] [∀ n,IsProbabilityMeasure (μ n)]
    {Ω : ℕ → Type*} [∀ n,MeasurableSpace (Ω n)] (η : ∀ n,Measure (Ω n)) [∀ n,IsProbabilityMeasure (η n)]
    (F : ∀ n,((ReferenceInput n × Ω n) × Finset (Fin n)) → ℝ) (mf : ∀ n,Measurable (F n))
    (normal : ProbabilityMeasure ℝ) (A : Set ℝ) (ma : MeasurableSet A) (bd : (normal : Measure ℝ) (frontier A)=0) :
    let P := referenceEnvironmentLaw ν μ
    let W n := (P n).prod (η n)
    let σ n := seeds (V:=Fin n) (k n).val (by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ (k n).isLt)
    let K n := seedObservableKernel (k n) (F n) (mf n)
    let J n := F n ⁻¹' A
    let passed n (g : ReferenceInput n) := {S | h n≤(closure (graph g.2) g.1 S).card}
    let Δ n := {z | z.2∈passed n z.1.1} ∆ J n
    let v := (normal : Measure ℝ).real A
    (∀ t : ℝ,Tendsto (fun n => ∫ z,‖charFun (K n z) t-charFun (normal : Measure ℝ) t‖^2 ∂W n) atTop (𝓝 0)) →
    Tendsto (fun n => ((W n).prod (σ n)).real (Δ n)) atTop (𝓝 0) →
    Tendsto (fun n => ∫ g,(conditionalTerminal (k n) (h n) (graph g.2) g.1-v)^2 ∂P n) atTop (𝓝 0) := by
  intro P W σ K J passed Δ v phases hit
  let rate (t : ℝ) (n : ℕ) (z : ReferenceInput n × Ω n) := charFun (K n z) t-charFun (normal : Measure ℝ) t
  have ct (t : ℝ) : Tendsto (fun i : Σ n,ReferenceInput n × Ω n => charFun (K i.1 i.2) t) (environmentFilter W)
      (𝓝 (charFun (normal : Measure ℝ) t)) := by
    apply phase_l2_environment_limit W (fun i : Σ n,ReferenceInput n × Ω n => charFun (K i.1 i.2) t) (charFun (normal : Measure ℝ) t) _ (phases t)
    intro n
    have cm : Measurable (fun z => charFun (K n z) t) := by
      simp only [charFun_apply_real]
      exact ((show Continuous (fun a : ℝ => Complex.exp ((t:ℂ)*a*Complex.I)) from
        Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).stronglyMeasurable.integral_kernel (κ:=K n)).measurable
    apply (integrable_const (4:ℝ)).mono' (((cm.sub_const _).norm).pow_const 2).aestronglyMeasurable
    apply Eventually.of_forall
    intro z
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have b : ‖rate t n z‖≤2 := (norm_sub_le ..).trans (by
      linarith only [norm_charFun_le_one (μ:=K n z) t,norm_charFun_le_one (μ:=(normal : Measure ℝ)) t])
    exact (pow_le_pow_left₀ (norm_nonneg _) b 2).trans_eq (by norm_num)
  have signs := shared_event_l2_from_conditional_phases W K normal ct A ma bd
  have costs := signs.add (hit.const_mul 2)
  rw [mul_zero,add_zero] at costs
  apply squeeze_zero' (.of_forall (fun _ => integral_nonneg (fun _ => sq_nonneg _))) _ costs
  apply Eventually.of_forall
  intro n
  have b := original_terminal_l2_sign_transfer (k n) (h n) (v:=v) ⟨measureReal_nonneg,measureReal_le_one⟩
    (ν n) (μ n) (η n) (J n) (mf n ma)
  simpa only [K,seed_observable_event _ _ _ _ ma,W,P,referenceEnvironmentLaw,J,v,σ,Δ,passed] using b
end GTAll.ERCenter
