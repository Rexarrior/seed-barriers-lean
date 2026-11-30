import GTAll.AnnealedTightInversion

namespace GTAll.GaussianLimit
open MeasureTheory Filter Topology Set

/-- A single finite measure on the real line has vanishing two-sided tails. -/
theorem real_tail_vanishes (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Tendsto (fun n : ℕ => μ.real {x : ℝ | (n:ℝ)< |x|}) atTop (𝓝 0) := by
  let E := fun n : ℕ => {x : ℝ | (n:ℝ)< |x|}
  have empty : (⋂ n,E n)=∅ := by
    apply Set.eq_empty_iff_forall_not_mem.mpr
    intro x all
    obtain ⟨n,hn⟩ := exists_nat_gt |x|
    exact (lt_asymm hn (mem_iInter.mp all n))
  have h := tendsto_measure_iInter_atTop (μ:=μ) (s:=E)
    (fun n => (isOpen_lt continuous_const continuous_abs).measurableSet.nullMeasurableSet)
    (fun i j ij x hx => show (i:ℝ)< |x| from lt_of_le_of_lt (Nat.cast_le.mpr ij) (show (j:ℝ)< |x| from hx)) ⟨0,measure_ne_top _ _⟩
  rw [empty,measure_empty] at h
  simpa only [ENNReal.toReal_zero] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h

theorem square_tail_price (μ : Measure ℝ) [IsProbabilityMeasure μ] (R : ℝ) (rp : 0<R)
    (int : Integrable (fun x : ℝ => x^2) μ) :
    μ.real {x : ℝ | R< |x|}≤(∫ x : ℝ,x^2 ∂μ)/R^2 := by
  let E := {x : ℝ | R< |x|}
  have hm : MeasurableSet E := (isOpen_lt continuous_const continuous_abs).measurableSet
  apply (le_div_iff₀ (sq_pos_of_pos rp)).mpr
  have pay : ∀ x : ℝ,E.indicator (fun _ : ℝ => R^2) x≤x^2 := by
    intro x
    by_cases hx : x∈E
    · rw [indicator_of_mem hx]
      exact (pow_le_pow_left₀ rp.le (le_of_lt (show R< |x| from hx)) 2).trans_eq (sq_abs x)
    · rw [indicator_of_not_mem hx]; exact sq_nonneg _
  have h := integral_mono ((integrable_const _).indicator hm) int pay
  rw [integral_indicator hm,setIntegral_const,smul_eq_mul] at h
  exact h

/-- The tightness needed for inversion follows solely from an eventual second
moment bound on the approximating laws. No moment of the target is assumed. -/
theorem weak_limit_of_bounded_moments (μ : ℕ → ProbabilityMeasure ℝ) (ν : ProbabilityMeasure ℝ)
    (chars : ∀ t,Tendsto (fun n => charFun (μ n : Measure ℝ) t) atTop (𝓝 (charFun (ν : Measure ℝ) t)))
    (B : ℝ) (bp : 0≤B) (mom : ∀ᶠ n in atTop, Integrable (fun x : ℝ => x^2) (μ n : Measure ℝ) ∧
      (∫ x : ℝ,x^2 ∂(μ n : Measure ℝ))≤B) : Tendsto μ atTop (𝓝 ν) := by
  apply weak_limit_of_tight_characteristics μ ν chars
  intro δ dp
  have limit := real_tail_vanishes (ν : Measure ℝ)
  have t := limit.eventually (gt_mem_nhds dp)
  obtain ⟨j,hj⟩ := eventually_atTop.mp t
  obtain ⟨l,hl⟩ := exists_nat_gt (Real.sqrt (B/δ)+1)
  let k := max j l
  have big := (Nat.cast_le (α:=ℝ)).mpr (Nat.le_max_right j l)
  have kp : 0<(k:ℝ) := by linarith only [Real.sqrt_nonneg (B/δ),hl,big]
  have sq : B/δ≤(k:ℝ)^2 := by
    rw [←Real.sq_sqrt (div_nonneg bp dp.le)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith only [hl,big]) 2
  have small := (div_le_iff₀ dp).mp sq
  refine ⟨k,kp,(hj k (Nat.le_max_left _ _)).le,?_⟩
  filter_upwards [mom] with n h
  apply (square_tail_price _ k kp h.1).trans
  exact (div_le_iff₀ (sq_pos_of_pos kp)).mpr (h.2.trans (small.trans_eq (mul_comm ..)))

end GTAll.GaussianLimit
