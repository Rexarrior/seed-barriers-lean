import GTAll.QuenchedPeriodicToSharedMean
namespace GTAll.Quenched
open Set Filter Topology MeasureTheory ProbabilityTheory GTAll.GaussianLimit
open scoped BoundedContinuousFunction

/-- Weak convergence of the seed kernel in shared-data probability. The
hypotheses are Fourier concentration and ordinary annealed tightness,
so there is no conditional second-moment or atom hypothesis on each row. -/
theorem shared_kernel_weak_of_phase_and_annealed_tightness {E : ℕ → Type*} [∀ n,MeasurableSpace (E n)]
    (P : ∀ n,Measure (E n)) [∀ n,IsProbabilityMeasure (P n)] (K : ∀ n,Kernel (E n) ℝ)
    [∀ n,IsMarkovKernel (K n)] (normal : ProbabilityMeasure ℝ)
    (chars : ∀ t : ℝ,Tendsto (fun i : Σ n,E n => charFun (K i.1 i.2) t) (environmentFilter P)
      (𝓝 (charFun (normal : Measure ℝ) t)))
    (tight : ∀ δ : ℝ,0<δ → ∃ R>0,(normal : Measure ℝ).real {x | R < |x|}≤δ ∧
      ∀ᶠ n in atTop,(∫ e,(K n e).real {x | R < |x|} ∂P n)≤δ) :
    Tendsto (fun i : Σ n,E n => (⟨K i.1 i.2,inferInstance⟩ : ProbabilityMeasure ℝ)) (environmentFilter P) (@nhds (ProbabilityMeasure ℝ) inferInstance normal) := by
  apply (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mpr
  intro f
  have paid := shared_continuous_tests_of_annealed_tightness P K normal chars tight f
  let d (i : Σ n,E n) := dist (∫ x,f x ∂K i.1 i.2) (∫ x,f x ∂(normal : Measure ℝ))
  have bound (M : Measure ℝ) [IsProbabilityMeasure M] : ‖∫ x,f x ∂M‖≤‖f‖ := by
    simpa only [measureReal_univ_eq_one,mul_one] using norm_integral_le_of_norm_le_const (μ:=M)
      (f:=fun x => f x) (.of_forall fun x => f.norm_coe_le_norm x)
  have int (n) : Integrable (fun e => d ⟨n,e⟩) (P n) := by
    apply (integrable_const (2*‖f‖)).mono' ((f.continuous.stronglyMeasurable.integral_kernel (κ:=K n)).measurable.dist measurable_const).aestronglyMeasurable
    apply Eventually.of_forall
    intro e
    rw [Real.norm_of_nonneg (show 0≤d ⟨n,e⟩ from dist_nonneg)]
    apply (dist_le_norm_add_norm ..).trans
    linarith only [bound (K n e),bound (normal : Measure ℝ)]
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  change Tendsto (fun n => (P n).real {e | ¬d ⟨n,e⟩<ε}) atTop (𝓝 0)
  apply squeeze_zero' (.of_forall fun _ => measureReal_nonneg) _ (by simpa only [zero_div] using paid.div_const ε)
  apply Eventually.of_forall
  intro n
  simp only [not_lt]
  apply (le_div_iff₀ ep).mpr
  rw [mul_comm]
  exact mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ => dist_nonneg) (int n) ε

/-- Every continuity-set probability of a shared seed kernel converges in
mean square, including the strict sign half-line for a nondegenerate normal. -/
theorem shared_kernel_event_mean_square {E : ℕ → Type*} [∀ n,MeasurableSpace (E n)]
    (P : ∀ n,Measure (E n)) [∀ n,IsProbabilityMeasure (P n)] (K : ∀ n,Kernel (E n) ℝ)
    [∀ n,IsMarkovKernel (K n)] (normal : ProbabilityMeasure ℝ)
    (weak : Tendsto (fun i : Σ n,E n => (⟨K i.1 i.2,inferInstance⟩ : ProbabilityMeasure ℝ)) (environmentFilter P) (@nhds (ProbabilityMeasure ℝ) inferInstance normal))
    (A : Set ℝ) (ma : MeasurableSet A) (boundary : (normal : Measure ℝ) (frontier A)=0) :
    Tendsto (fun n => ∫ e,((K n e).real A-(normal : Measure ℝ).real A)^2 ∂P n) atTop (𝓝 0) := by
  let v := (normal : Measure ℝ).real A
  have p := (ENNReal.tendsto_toReal (measure_ne_top (normal : Measure ℝ) A)).comp
    (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' weak boundary)
  change Tendsto (fun i : Σ n,E n => (K i.1 i.2).real A) (environmentFilter P) (𝓝 v) at p
  have sq := (p.sub_const v).pow 2
  rw [sub_self,zero_pow (by decide : 2≠0)] at sq
  apply bounded_environment_mean_vanishes P _ 1 _ _ sq
  · exact fun n => ((((K n).measurable_coe ma).ennreal_toReal).sub_const v).pow_const 2
  · intro i
    refine ⟨sq_nonneg _,?_⟩
    have x := show |(K i.1 i.2).real A-v|≤1 from abs_le.mpr ⟨by
      linarith only [(show 0≤(K i.1 i.2).real A from measureReal_nonneg),(show v≤1 from measureReal_le_one)],by
      linarith only [(show (K i.1 i.2).real A≤1 from measureReal_le_one),(show 0≤v from measureReal_nonneg)]⟩
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) x 2
end GTAll.Quenched
