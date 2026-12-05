import GTAll.PrescribedGaussianIncrementMesh
import GTAll.PrescribedMeshLawTransfer
import GTAll.PrescribedBrownianFiniteCharacteristic
namespace GTAll.Prescribed
open Finset MeasureTheory ProbabilityTheory Filter Topology Real GTAll.Clocks GTAll.GaussianLimit GTAll.ERCenter
open scoped BoundedContinuousFunction

/-- Joint weak convergence on a fixed time mesh, including repeated times,
against every bounded continuous function of the entire vector. Every
coordinate is obtained from the same physical original clock sample. -/
theorem physical_brownian_joint_mesh_weak (c C q β : ℝ) (cp : 0<c) (qp : 0<q) (βp : 0<β)
    (βq : β<q) (β1 : β<1) (j : ∀ n,Fin n → ℕ) (d : ℕ → ℝ) (S : ∀ n,Finset (Fin n))
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (dg : Tendsto d atTop atTop)
    (growth : Tendsto (fun n : ℕ => d n^4/n) atTop (𝓝 0))
    (degrees : ∀ᶠ n in atTop,(∀ i,0<j n i) ∧ mean (fun i => (j n i:ℝ))=d n ∧
      ∀ i,|(j n i:ℝ)-d n|≤C*sqrt (d n))
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n ∧ q≤(ν n).real {2}) :
    let A n := K (j n) (d n) (thresholdCDF (ν n))
    let a (n : ℕ) := brownianSeedUnit n (A n)
    let u (n : ℕ) := brownianClockUnit n (A n)
    ∀ X : ℝ,(∀ᶠ n in atTop,((S n).card:ℝ)≤X*a n) → ∀ m : ℕ,∀ v : Fin m → NNReal,
    let t (i : Fin m) := ∑ k : Fin m, (if k ≤ i then (v k:ℝ) else 0)
    let F (n : ℕ) (z : ∀ i,(Fin (j n i) → ℝ)×ℕ) (i : Fin m) := (d n*a n)⁻¹*ordinaryField (j n) (S n) (ν n) (t i*u n) z
    let Y (z : Fin m → ℝ) (i : Fin m) := ∑ k : Fin m, (if k ≤ i then z k else 0)
    ∀ f : (Fin m → ℝ) →ᵇ ℝ,
      Tendsto (fun n => ∫ z,f (F n z) ∂Measure.pi (fun i => clockRowLaw (j n i) (ν n))) atTop
        (𝓝 (∫ z,f (Y z) ∂Measure.pi (fun i => gaussianReal 0 (v i)))) := by
  classical
  intro A a u X cap m v t F Y f
  let P n := Measure.pi (fun i => clockRowLaw (j n i) (ν n))
  let Q := Measure.pi (fun i => gaussianReal 0 (v i))
  let H (n : ℕ) (i : Fin m) := ordinaryField (j n) (S n) (ν n) (t i*u n)
  have tn (i) : 0≤t i := sum_nonneg (fun k _ => by split_ifs <;> positivity)
  have field (n i) : MemLp (H n i) 2 (P n) := by
    unfold H ordinaryField
    apply memLp_finset_sum
    intro z _
    by_cases hit : z∈S n
    · simp only [hit,if_true]; exact memLp_const 0
    · simp only [hit,if_false]
      have loss : MemLp (ordinaryLoss (j n z) (t i*u n)) 2 (clockRowLaw (j n z) (ν n)) := by
        apply MemLp.of_bound (ordinary_loss_measurable _ _).aestronglyMeasurable (j n z:ℝ)
        exact .of_forall (fun w => by unfold ordinaryLoss; split <;> simp)
      exact (loss.sub (memLp_const _)).comp_measurePreserving (coordinate_law (fun z => clockRowLaw (j n z) (ν n)) z)
  have fm (n) : Measurable (F n) := by
    apply measurable_pi_lambda
    intro i
    apply Measurable.const_mul
    unfold ordinaryField
    apply Finset.measurable_sum
    intro z _
    by_cases hit : z∈S n
    · simp only [hit,if_true]; exact measurable_const
    · simp only [hit,if_false]
      exact ((ordinary_loss_measurable _ _).comp (measurable_pi_apply z)).sub_const _
  have ym : Measurable Y := by
    apply measurable_pi_lambda
    intro i
    exact Finset.measurable_sum _ (fun k _ => by by_cases h : k ≤ i <;> simp only [h,if_true,if_false]; exacts [measurable_pi_apply k,measurable_const])
  have chars (w : Fin m → ℝ) := physical_brownian_finite_characteristic c C q β cp qp βp βq β1 j d S ν dg growth degrees atoms X cap (Fin m) t w tn
  have cf (w : Fin m → ℝ) : Tendsto (fun n => ∫ z,Complex.exp (((∑ i,w i*F n z i:ℝ):ℂ)*Complex.I) ∂P n) atTop
      (𝓝 (∫ z,Complex.exp (((∑ i,w i*Y z i:ℝ):ℂ)*Complex.I) ∂Q)) := by
    have target : (∫ z,Complex.exp (((∑ i,w i*Y z i:ℝ):ℂ)*Complex.I) ∂Q)=
        Complex.exp (-((∑ i,∑ j,w i*w j*min (t i) (t j):ℝ):ℂ)/2) :=
      (finite_gaussian_increment_projection v w).trans (congrArg (fun r : ℝ => Complex.exp (-(r:ℂ)/2)) (gaussian_mesh_variance_minimum v w))
    rw [target]
    apply (chars w).congr
    intro n
    apply integral_congr_ae
    refine .of_forall (fun z => ?_)
    have id : (∑ i,w i*F n z i)=(d n*a n)⁻¹*∑ i,w i*H n i z := by
      rw [mul_sum]; exact sum_congr rfl (fun i _ => by dsimp only [F,H]; ring)
    exact congrArg (fun r : ℝ => Complex.exp ((r:ℂ)*Complex.I)) id.symm
  have moment (n i) : Integrable (fun z => (F n z i)^2) (P n) := by
    have x := (field n i).const_mul ((d n*a n)⁻¹)
    exact (memLp_two_iff_integrable_sq x.1).mp x
  have coord (i) : Tendsto (fun n => ∫ z,(F n z i)^2 ∂P n) atTop (𝓝 (t i)) := by
    have var := physical_brownian_finite_linear_variance c C q β cp qp βp βq β1 j d S ν dg growth degrees atoms X cap Unit (fun _ => t i) (fun _ => 1) (fun _ => tn i)
    simp only [Fintype.sum_unique,one_mul,min_self] at var
    apply var.congr
    intro n
    dsimp only [F,P,a,u,A]
    simp only [mul_pow,integral_const_mul,inv_pow,div_eq_mul_inv,mul_comm]
  have sums := tendsto_finset_sum univ (fun i _ => coord i)
  have bound := sums.eventually (gt_mem_nhds (show (∑ i,t i)<(∑ i,t i)+1 by linarith))
  apply joint_observed_law_limit _ P F fm Q Y ym cf ((∑ i,t i)+1) (by positivity) _ f
  filter_upwards [bound] with n h
  exact ⟨integrable_finset_sum _ (fun i _ => moment n i),by rw [integral_finset_sum _ (fun i _ => moment n i)]; exact h.le⟩
end GTAll.Prescribed
