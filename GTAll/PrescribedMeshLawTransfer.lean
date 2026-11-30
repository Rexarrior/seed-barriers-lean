import GTAll.PrescribedMeshSecondTightness
namespace GTAll.GaussianLimit
open Filter Topology MeasureTheory Finset
open scoped BoundedContinuousFunction

/-- Joint convergence for observations living on different original sample
spaces. The measured vector itself is used to push the law forward. -/
theorem joint_observed_law_limit {I : Type*} [Fintype I] (Ω : ℕ → Type*) [∀ n,MeasurableSpace (Ω n)]
    (P : ∀ n,Measure (Ω n)) [∀ n,IsProbabilityMeasure (P n)] (F : ∀ n,Ω n → I → ℝ)
    (meas : ∀ n,Measurable (F n)) {Z : Type*} [MeasurableSpace Z] (Q : Measure Z) [IsProbabilityMeasure Q]
    (Y : Z → I → ℝ) (ym : Measurable Y)
    (cf : ∀ w : I → ℝ,Tendsto (fun n => ∫ z,Complex.exp (((∑ i,w i*F n z i:ℝ):ℂ)*Complex.I) ∂P n) atTop
      (𝓝 (∫ z,Complex.exp (((∑ i,w i*Y z i:ℝ):ℂ)*Complex.I) ∂Q)))
    (B : ℝ) (bn : 0≤B) (cost : ∀ᶠ n in atTop,Integrable (fun z => ∑ i,(F n z i)^2) (P n) ∧
      (∫ z,∑ i,(F n z i)^2 ∂P n)≤B) (f : (I → ℝ) →ᵇ ℝ) :
    Tendsto (fun n => ∫ z,f (F n z) ∂P n) atTop (𝓝 (∫ z,f (Y z) ∂Q)) := by
  let μ (n : ℕ) : ProbabilityMeasure (I → ℝ) := ⟨(P n).map (F n),isProbabilityMeasure_map (meas n).aemeasurable⟩
  let ν : ProbabilityMeasure (I → ℝ) := ⟨Q.map Y,isProbabilityMeasure_map ym.aemeasurable⟩
  let test (w x : I → ℝ) := Complex.exp (((∑ i,w i*x i:ℝ):ℂ)*Complex.I)
  have ct (w : I → ℝ) : Continuous (test w) := by unfold test; fun_prop
  have chars (w : I → ℝ) : Tendsto (fun n => ∫ x,test w x ∂(μ n : Measure (I → ℝ))) atTop
      (𝓝 (∫ x,test w x ∂(ν : Measure (I → ℝ)))) := by
    have eq (n : ℕ) : (∫ x,test w x ∂(μ n : Measure (I → ℝ)))=∫ z,test w (F n z) ∂P n :=
      integral_map (meas n).aemeasurable (ct w).aestronglyMeasurable
    have endEq : (∫ x,test w x ∂(ν : Measure (I → ℝ)))=∫ z,test w (Y z) ∂Q :=
      integral_map ym.aemeasurable (ct w).aestronglyMeasurable
    simp only [eq,endEq]
    exact cf w
  have cond : ∀ᶠ n in atTop,Integrable (fun x : I → ℝ => ∑ i,(x i)^2) (μ n : Measure (I → ℝ)) ∧
      (∫ x : I → ℝ,∑ i,(x i)^2 ∂(μ n : Measure (I → ℝ)))≤B := by
    filter_upwards [cost] with n h
    have cont : Continuous (fun x : I → ℝ => ∑ i,(x i)^2) := by fun_prop
    constructor
    · exact (integrable_map_measure cont.aestronglyMeasurable (meas n).aemeasurable).mpr h.1
    · change (∫ x : I → ℝ,∑ i,(x i)^2 ∂(P n).map (F n))≤B
      rw [integral_map (meas n).aemeasurable cont.aestronglyMeasurable]; exact h.2
  have lim := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (joint_weak_limit_of_second_moments atTop μ ν chars B bn cond) f
  have a (n) : (∫ x,f x ∂(μ n : Measure (I → ℝ)))=∫ z,f (F n z) ∂P n :=
    integral_map (meas n).aemeasurable f.continuous.aestronglyMeasurable
  have b : (∫ x,f x ∂(ν : Measure (I → ℝ)))=∫ z,f (Y z) ∂Q :=
    integral_map ym.aemeasurable f.continuous.aestronglyMeasurable
  simpa only [a,b] using lim
end GTAll.GaussianLimit
