import GTAll.ReferenceEnvironmentFilter
namespace GTAll.Quenched
open MeasureTheory Set Filter Topology

/-- For arbitrary shared data, bounded convergence in environment
probability implies convergence of the unconditional first moment. -/
theorem bounded_environment_mean_vanishes {E : ℕ → Type*} [∀ n,MeasurableSpace (E n)]
    (P : ∀ n,Measure (E n)) [∀ n,IsProbabilityMeasure (P n)] (F : (Σ n,E n) → ℝ)
    (C : ℝ) (mf : ∀ n,Measurable (fun x => F ⟨n,x⟩))
    (range : ∀ i,F i∈Icc 0 C) (lim : Tendsto F (environmentFilter P) (𝓝 0)) :
    Tendsto (fun n => ∫ e,F ⟨n,e⟩ ∂P n) atTop (𝓝 0) := by
  classical
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  have hp := half_pos ep
  have tail := (environment_limit_iff P F 0).mp lim (ε/2) hp
  have tiny := (tail.const_mul C).eventually (gt_mem_nhds (show C*0<ε/2 by simpa only [mul_zero] using hp))
  filter_upwards [tiny] with n few
  let B := {e : E n | ε/2≤F ⟨n,e⟩}
  have mb : MeasurableSet B := measurableSet_le measurable_const (mf n)
  have pos (e : E n) := (range ⟨n,e⟩).1
  have int : Integrable (fun e => F ⟨n,e⟩) (P n) := (integrable_const C).mono' (mf n).aestronglyMeasurable
    (.of_forall fun e => (Real.norm_of_nonneg (pos e)).le.trans (range ⟨n,e⟩).2)
  have ib := (integrable_const (μ:=P n) C).indicator mb
  have ub := integral_mono int ((integrable_const (ε/2)).add ib)
    (fun e => show F ⟨n,e⟩≤ε/2+B.indicator (fun _ => C) e by
      by_cases h : e∈B
      · rw [indicator_of_mem h]; linarith only [(range ⟨n,e⟩).2,hp]
      · rw [indicator_of_not_mem h,add_zero]; exact (lt_of_not_ge h).le)
  change (∫ e,F ⟨n,e⟩ ∂P n)≤∫ e,ε/2+B.indicator (fun _ => C) e ∂P n at ub
  rw [integral_add (integrable_const _) ib,integral_const,integral_indicator mb,setIntegral_const] at ub
  simp only [measureReal_univ_eq_one,one_smul,smul_eq_mul] at ub
  simp only [sub_zero,abs_of_nonneg (pos _)] at few
  change C*(P n).real B<ε/2 at few
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg pos)]
  nlinarith only [ub,few]
end GTAll.Quenched
