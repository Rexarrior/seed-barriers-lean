import GTAll.PrescribedJointWeakLimit
namespace GTAll.GaussianLimit
open Filter Topology MeasureTheory Set Finset Real

private theorem boxes_shrink {I : Type*} [Fintype I] (ν : Measure (I → ℝ)) [IsFiniteMeasure ν] :
    Tendsto (fun n : ℕ => ν.real {x | ∃ i,(n:ℝ) < |x i|}) atTop (𝓝 0) := by
  let E (n : ℕ) := {x : I → ℝ | ∃ i,(n:ℝ) < |x i|}
  have eq (n : ℕ) : E n=⋃ i : I,{x : I → ℝ | (n:ℝ) < |x i|} := by ext x; simp [E]
  have empty : (⋂ n,E n)=∅ := by
    apply Set.eq_empty_iff_forall_not_mem.mpr
    intro x all
    obtain ⟨n,hn⟩ := exists_nat_gt ‖x‖
    obtain ⟨i,large⟩ := mem_iInter.mp all n
    have one : |x i|≤‖x‖ := norm_le_pi_norm x i
    exact (not_lt_of_ge one) (hn.trans large)
  have meas (n) : MeasurableSet (E n) := by
    rw [eq]
    exact MeasurableSet.iUnion (fun i => measurableSet_lt measurable_const ((measurable_pi_apply i).abs))
  have h := tendsto_measure_iInter_atTop (μ:=ν) (s:=E)
    (fun n => (meas n).nullMeasurableSet)
    (fun i j ij x hx => by obtain ⟨v,gt⟩ := hx; exact ⟨v,lt_of_le_of_lt (Nat.cast_le.mpr ij) gt⟩) ⟨0,measure_ne_top _ _⟩
  rw [empty,measure_empty] at h
  simpa only [ENNReal.toReal_zero] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h

/-- Finite vector second-moment tightness and joint convergence, using
the sum of the actual squared coordinates and allowing a singular target. -/
theorem joint_weak_limit_of_second_moments {I J : Type*} [Fintype I] (l : Filter J)
    (μ : J → ProbabilityMeasure (I → ℝ)) (ν : ProbabilityMeasure (I → ℝ))
    (cf : ∀ w : I → ℝ,Tendsto (fun n => ∫ x,Complex.exp (((∑ i,w i*x i:ℝ):ℂ)*Complex.I) ∂(μ n : Measure (I → ℝ))) l
      (𝓝 (∫ x,Complex.exp (((∑ i,w i*x i:ℝ):ℂ)*Complex.I) ∂(ν : Measure (I → ℝ)))))
    (B : ℝ) (non : 0≤B) (mom : ∀ᶠ n in l,
      Integrable (fun x : I → ℝ => ∑ i,(x i)^2) (μ n : Measure _) ∧
      (∫ x : I → ℝ,∑ i,(x i)^2 ∂(μ n : Measure _))≤B) : Tendsto μ l (𝓝 ν) := by
  classical
  apply joint_weak_limit_of_tight_characteristics l μ ν cf
  intro δ dp
  obtain ⟨j,hj⟩ := eventually_atTop.mp ((boxes_shrink (ν : Measure (I → ℝ))).eventually (gt_mem_nhds dp))
  obtain ⟨t,ht⟩ := exists_nat_gt (sqrt (B/δ)+1)
  let k := max j t
  have big : (t:ℝ)≤k := Nat.cast_le.mpr (le_max_right _ _)
  have kp : 0<(k:ℝ) := by linarith only [sqrt_nonneg (B/δ),ht,big]
  have cap : B/δ≤(k:ℝ)^2 := by
    rw [←Real.sq_sqrt (div_nonneg non dp.le)]
    exact pow_le_pow_left₀ (sqrt_nonneg _) (by linarith only [ht,big]) 2
  refine ⟨k,kp,(hj k (le_max_left _ _)).le,?_⟩
  filter_upwards [mom] with n m
  let E := {x : I → ℝ | ∃ i,(k:ℝ) < |x i|}
  let U := {x : I → ℝ | (k:ℝ)^2≤∑ i,(x i)^2}
  have sub : E⊆U := by
    rintro x ⟨i,large⟩
    have first := pow_le_pow_left₀ kp.le large.le 2
    rw [sq_abs] at first
    exact first.trans (single_le_sum (fun i _ => sq_nonneg (x i)) (mem_univ i))
  have paid := mul_meas_ge_le_integral_of_nonneg (μ:=(μ n : Measure _)) (f:=fun x : I → ℝ => ∑ i,(x i)^2)
    (.of_forall (fun x => sum_nonneg (fun _ _ => sq_nonneg _))) m.1 ((k:ℝ)^2)
  have estimate := (mul_le_mul_of_nonneg_left (measureReal_mono (μ:=(μ n : Measure _)) sub) (sq_nonneg (k:ℝ))).trans (paid.trans m.2)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos kp)
  linarith only [estimate,(div_le_iff₀ dp).mp cap]
end GTAll.GaussianLimit
