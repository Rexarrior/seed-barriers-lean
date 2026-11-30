import GTAll.PrescribedOriginalBrownianJointMesh
import GTAll.PrescribedGaussianMeshWalls
import GTAll.PrescribedMeshCrossingLimit
namespace GTAll.Prescribed
open Finset MeasureTheory ProbabilityTheory Filter Topology Real GTAll.Clocks GTAll.GaussianLimit GTAll.ERCenter

/-- Simultaneous crossing of arbitrary deterministic barriers on an
ordered physical time mesh. The private seeds have exact fixed labels.
Only a threshold at a deterministic zero-time observation needs a
nonzero-wall restriction. -/
theorem physical_brownian_joint_mesh_crossing (c C q β : ℝ) (cp : 0<c) (qp : 0<q) (βp : 0<β)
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
    ∀ h : Fin m → ℝ,(∀ i,(∑ k : Fin m,if k ≤ i then v k else 0)=0 → h i≠0) →
    Tendsto (fun n => (Measure.pi (fun i => clockRowLaw (j n i) (ν n))).real {z | ∀ i,h i<F n z i}) atTop
      (𝓝 ((Measure.pi (fun i => gaussianReal 0 (v i))).real {z | ∀ i,h i<Y z i})) := by
  intro A a u X cap m v t F Y h zero
  let P n := Measure.pi (fun i => clockRowLaw (j n i) (ν n))
  let Q := Measure.pi (fun i => gaussianReal 0 (v i))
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
  have ym : Measurable Y := measurable_pi_lambda _ (fun i => Finset.measurable_sum _ (fun k _ => by
    by_cases ki : k ≤ i <;> simp only [ki,if_true,if_false] <;> first | exact measurable_pi_apply k | exact measurable_const))
  exact finite_mesh_crossing_limit atTop P Q F Y fm ym
    (physical_brownian_joint_mesh_weak c C q β cp qp βp βq β1 j d S ν dg growth degrees atoms X cap m v)
    h (fun i => gaussian_cumulative_mesh_wall v i (h i) (zero i))
end GTAll.Prescribed
