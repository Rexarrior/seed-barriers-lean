import GTAll.PrescribedPathMeshExpectation
import GTAll.PrescribedCompactGridPassage
namespace GTAll.Prescribed
open Set Filter Topology MeasureTheory Real
open scoped BoundedContinuousFunction

/-- Test expectations on a continuous limiting field converge as the
mesh gets finer. The scalar full-path observable is automatically
a.e. measurable through its sampled approximations. -/
theorem continuous_limit_mesh_expectation {W : Type*} [MeasurableSpace W] (Q : Measure W) [IsProbabilityMeasure Q]
    (Y : W → ℝ → ℝ) (ym : ∀ t,Measurable fun w => Y w t) {R : ℝ} (rp : 0<R)
    (paths : ∀ᵐ w ∂Q,ContinuousOn (Y w) (Icc 0 R)) (Φ : (ℝ → ℝ) → ℝ) (bound : ∀ f,|Φ f|≤1)
    (lip : ∀ f g δ,(∀ t∈Icc 0 R,|f t-g t|≤δ) → |Φ f-Φ g|≤δ) :
    Tendsto (fun N : ℕ => ∫ w,boundedMeshTest R N Φ bound lip (fun i => Y w (i.val*(R/N))) ∂Q)
      atTop (𝓝 (∫ w,Φ (Y w) ∂Q)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
  · exact fun N => ((boundedMeshTest R N Φ bound lip).continuous.measurable.comp (measurable_pi_lambda _ fun i => ym _)).aestronglyMeasurable
  · exact integrable_const 1
  · exact fun N => .of_forall fun w => by simpa only [Real.norm_eq_abs] using
      (bound (fun t => Y w ((meshCoordinate R N t).val*(R/N))))
  · filter_upwards [paths] with w ct
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    obtain ⟨δ,dp,modulus⟩ := Metric.uniformContinuousOn_iff_le.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous ct) (ε/2) (half_pos ep)
    filter_upwards [eventually_gt_atTop (0:ℕ),(tendsto_const_div_atTop_nhds_zero_nat R).eventually (gt_mem_nhds dp)] with N pos small
    have h := path_test_mesh_error rp pos Φ bound lip (Y w) (ε/2) (fun s hs t ht gap => by
      exact (by simpa only [Real.dist_eq] using modulus t ht s hs (show dist t s≤δ by simpa only [Real.dist_eq] using gap.trans small.le)))
    rw [Real.dist_eq,abs_sub_comm]
    exact h.trans_lt (half_lt_self ep)

/-- The finite-dimensional mesh limits and the real-time modulus of the
jump field yield convergence for every bounded, measurable unit-Lipschitz
functional of its entire compact path. -/
theorem compact_functional_from_mesh_fields {Ω : ℕ → Type*} [∀ n,MeasurableSpace (Ω n)]
    (P : ∀ n,Measure (Ω n)) [∀ n,IsProbabilityMeasure (P n)]
    (X : ∀ n,Ω n → ℝ → ℝ) (xm : ∀ n t,Measurable fun w => X n w t)
    {W : Type*} [MeasurableSpace W] (Q : Measure W) [IsProbabilityMeasure Q]
    (Y : W → ℝ → ℝ) (ym : ∀ t,Measurable fun w => Y w t) {R : ℝ} (rp : 0<R)
    (paths : ∀ᵐ w ∂Q,ContinuousOn (Y w) (Icc 0 R))
    (osc : ∀ ε>0,∀ η>0,∃ N : ℕ,0<N ∧ ∀ᶠ n in atTop,
      (P n).real {w | ∃ s∈Icc 0 R,∃ t∈Icc 0 R,|t-s|≤R/N ∧ ε≤|X n w t-X n w s|}<η)
    (grid : ∀ N : ℕ,0<N → ∀ f : (Fin (N+1) → ℝ) →ᵇ ℝ,
      Tendsto (fun n => ∫ w,f (fun i => X n w (i.val*(R/N))) ∂P n) atTop
        (𝓝 (∫ w,f (fun i => Y w (i.val*(R/N))) ∂Q)))
    (Φ : (ℝ → ℝ) → ℝ) (bound : ∀ f,|Φ f|≤1)
    (lip : ∀ f g δ,(∀ t∈Icc 0 R,|f t-g t|≤δ) → |Φ f-Φ g|≤δ)
    (obs : ∀ n,Measurable fun w => Φ (X n w)) :
    Tendsto (fun n => ∫ w,Φ (X n w) ∂P n) atTop (𝓝 (∫ w,Φ (Y w) ∂Q)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  let z := ε/8
  have zp : 0<z := by dsimp only [z]; positivity
  obtain ⟨K,kp,oscK⟩ := osc z zp z zp
  have tend := continuous_limit_mesh_expectation Q Y ym rp paths Φ bound lip
  obtain ⟨N,widen,ng⟩ := ((eventually_ge_atTop K).and (Metric.tendsto_nhds.mp tend z zp)).exists
  have pos := kp.trans_le widen
  have mesh : R/N≤R/K := div_le_div_of_nonneg_left rp.le (by exact_mod_cast kp) (by exact_mod_cast widen)
  let f := boundedMeshTest R N Φ bound lip
  filter_upwards [oscK,Metric.tendsto_nhds.mp (grid N pos f) z zp] with n first second
  have err := compact_mesh_test_mean_error (P n) (X n) (xm n) Φ R rp N pos bound lip (obs n) z zp.le
  have price : (P n).real {w | ∃ s∈Icc 0 R,∃ t∈Icc 0 R,|t-s|≤R/N ∧ z≤|X n w t-X n w s|}<z :=
    lt_of_le_of_lt (measureReal_mono (μ:=P n) (fun _ h => by obtain ⟨s,hs,t,ht,dg,loss⟩ := h; exact ⟨s,hs,t,ht,dg.trans mesh,loss⟩)) first
  simp only [Real.dist_eq] at ng second ⊢
  have c₁ := abs_sub_le (∫ w,Φ (X n w) ∂P n) (∫ w,f (fun i => X n w (i.val*(R/N))) ∂P n) (∫ w,Φ (Y w) ∂Q)
  have c₂ := abs_sub_le (∫ w,f (fun i => X n w (i.val*(R/N))) ∂P n) (∫ w,f (fun i => Y w (i.val*(R/N))) ∂Q) (∫ w,Φ (Y w) ∂Q)
  dsimp only [f,z] at *
  linarith only [c₁,c₂,err,price,ng,second,ep]
end GTAll.Prescribed
