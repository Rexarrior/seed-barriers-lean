import GTAll.ReferenceFilteredWeakLimit
import GTAll.ReferenceEnvironmentFilter
namespace GTAll.Quenched
open Set MeasureTheory Filter Topology Complex GTAll.GaussianLimit
open scoped BoundedContinuousFunction

/-- An averaged squared phase discrepancy controls convergence of the
actual conditional phase over the full shared data, including continuous
clocks. This form needs no countability or discreteness of the data. -/
theorem phase_l2_environment_limit {E : ℕ → Type*} [∀ n,MeasurableSpace (E n)]
    (P : ∀ n,Measure (E n)) [∀ n,IsProbabilityMeasure (P n)] (Z : (Σ n,E n) → ℂ) (a : ℂ)
    (int : ∀ n,Integrable (fun e => ‖Z ⟨n,e⟩-a‖^2) (P n))
    (small : Tendsto (fun n => ∫ e,‖Z ⟨n,e⟩-a‖^2 ∂P n) atTop (𝓝 0)) :
    Tendsto Z (environmentFilter P) (𝓝 a) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  change Tendsto (fun n => (P n).real {e | ¬dist (Z ⟨n,e⟩) a<ε}) atTop (𝓝 0)
  apply squeeze_zero' (.of_forall fun _ => measureReal_nonneg) _ (by simpa only [zero_div] using small.div_const (ε^2))
  apply Eventually.of_forall
  intro n
  have sub : {e | ¬dist (Z ⟨n,e⟩) a<ε}⊆{e | ε^2≤‖Z ⟨n,e⟩-a‖^2} := by
    intro e he
    exact pow_le_pow_left₀ ep.le (by simpa only [dist_eq_norm,not_lt] using he) 2
  apply (measureReal_mono (μ:=P n) sub).trans
  apply (le_div_iff₀ (sq_pos_of_pos ep)).mpr
  rw [mul_comm]
  exact mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ => sq_nonneg _) (int n) (ε^2)

/-- Every continuous periodic test of the seed-only conditional law
concentrates once the full shared-data phase does, at each fixed frequency. -/
theorem conditional_periodic_tests_of_phase_l2 {E : ℕ → Type*} [∀ n,MeasurableSpace (E n)]
    (P : ∀ n,Measure (E n)) [∀ n,IsProbabilityMeasure (P n)] (law : (Σ n,E n) → ProbabilityMeasure ℝ)
    (normal : ProbabilityMeasure ℝ)
    (int : ∀ t : ℝ,∀ n,Integrable (fun e => ‖charFun (law ⟨n,e⟩ : Measure ℝ) t-charFun (normal : Measure ℝ) t‖^2) (P n))
    (ph : ∀ t : ℝ,Tendsto (fun n => ∫ e,‖charFun (law ⟨n,e⟩ : Measure ℝ) t-charFun (normal : Measure ℝ) t‖^2 ∂P n) atTop (𝓝 0))
    {T : ℝ} [Fact (0<T)] (f : C(AddCircle T,ℂ)) :
    Tendsto (fun i => GTAll.GaussianLimit.periodicAverage (law i : Measure ℝ) f) (environmentFilter P)
      (𝓝 (GTAll.GaussianLimit.periodicAverage (normal : Measure ℝ) f)) := by
  exact filtered_periodic_test_limit (environmentFilter P) (fun i => (law i : Measure ℝ)) (normal : Measure ℝ)
    (fun t => phase_l2_environment_limit P _ _ (int t) (ph t)) f
end GTAll.Quenched
