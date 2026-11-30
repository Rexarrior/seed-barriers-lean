import GTAll.PrescribedCompactFunctionalLimit
import GTAll.PrescribedUniformMeshWalls
import GTAll.PrescribedDriftedCompactModulus
namespace GTAll.Prescribed
open Finset Set MeasureTheory ProbabilityTheory Filter Topology Real GTAll.Clocks GTAll.GaussianLimit GTAll.ERCenter

/-- Compact functional convergence of the original ordinary fluctuation
with continuous deterministic drift, for arbitrary admissible fixed seed
identities. It tests the path, not only its minimum. -/
theorem physical_compact_path_test_law (c C q β : ℝ) (cp : 0<c) (qp : 0<q) (βp : 0<β)
    (βq : β<q) (β1 : β<1) (j : ∀ n,Fin n → ℕ) (d : ℕ → ℝ) (S : ∀ n,Finset (Fin n))
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (dg : Tendsto d atTop atTop)
    (growth : Tendsto (fun n : ℕ => d n^4/n) atTop (𝓝 0))
    (degrees : ∀ᶠ n in atTop,(∀ i,0<j n i) ∧ mean (fun i => (j n i:ℝ))=d n ∧
      ∀ i,|(j n i:ℝ)-d n|≤C*sqrt (d n))
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n ∧ q≤(ν n).real {2})
    {W : Type*} [MeasurableSpace W] (Q : Measure W) [IsProbabilityMeasure Q]
    (B : ℝ → W → ℝ) (coord : ∀ t,Measurable (B t)) (R : ℝ) (rp : 0<R)
    (g : ℝ → ℝ) (gc : ContinuousOn g (Set.Icc 0 R))
    (paths : ∀ᵐ ω ∂Q,ContinuousOn (fun t => B t ω) (Set.Icc 0 R))
    (grid : ∀ N : ℕ,0<N →
      let h := (R/N).toNNReal
      let v (i : Fin (N+1)) := if i=0 then 0 else h
      Q.map (fun ω (i : Fin (N+1)) => B (i.val*(R/N)) ω)=
        (Measure.pi (fun i => gaussianReal 0 (v i))).map
          (fun z (i : Fin (N+1)) => ∑ k : Fin (N+1),if k ≤ i then z k else 0)) :
    let A n := K (j n) (d n) (thresholdCDF (ν n))
    let a (n : ℕ) := brownianSeedUnit n (A n)
    let u (n : ℕ) := brownianClockUnit n (A n)
    ∀ X : ℝ,(∀ᶠ n in atTop,((S n).card:ℝ)≤X*a n) →
    let F (n : ℕ) (z : ∀ i,(Fin (j n i) → ℝ)×ℕ) (s : ℝ) :=
      (d n*a n)⁻¹*ordinaryField (j n) (S n) (ν n) (s*u n) z+g s
    ∀ (Φ : (ℝ → ℝ) → ℝ), (∀ f,|Φ f|≤1) →
      (∀ f h δ,(∀ t∈Icc 0 R,|f t-h t|≤δ) → |Φ f-Φ h|≤δ) →
      (∀ n,Measurable fun z => Φ (F n z)) →
      Tendsto (fun n => ∫ z,Φ (F n z) ∂Measure.pi (fun i => clockRowLaw (j n i) (ν n))) atTop
        (𝓝 (∫ w,Φ (fun t => B t w+g t) ∂Q)) := by
  intro A a u X cap F Φ bound lip obs
  let P n := Measure.pi (fun i => clockRowLaw (j n i) (ν n))
  have fm n s : Measurable (fun z => F n z s) := by
    apply Measurable.add_const
    apply Measurable.const_mul
    unfold ordinaryField
    apply Finset.measurable_sum
    intro i _
    by_cases h : i∈S n
    · simp only [h,if_true]; exact measurable_const
    · simp only [h,if_false]
      exact ((ordinary_loss_measurable _ _).comp (measurable_pi_apply i)).sub_const _
  apply compact_functional_from_mesh_fields P F fm Q (fun w t => B t w+g t) (fun t => (coord t).add_const _) rp
    (paths.mono fun _ ct => ct.add gc) _ _ Φ bound lip obs
  · intro ε ep η hp
    obtain ⟨N,np,all⟩ := original_drifted_compact_modulus c C q β cp qp βp βq β1 j d ν dg growth degrees atoms R rp g gc ε ep η hp
    exact ⟨N,np,all.mono fun n h => h (S n)⟩
  · intro N np f
    let δ := R/N
    let h := δ.toNNReal
    let v (i : Fin (N+1)) := if i=0 then 0 else h
    let Y (z : Fin (N+1) → ℝ) (i : Fin (N+1)) := ∑ k : Fin (N+1),if k ≤ i then z k else 0
    let U (w : W) (i : Fin (N+1)) := B (i.val*δ) w
    let G := Measure.pi (fun i => gaussianReal 0 (v i))
    let shift : C((Fin (N+1) → ℝ),Fin (N+1) → ℝ) := ⟨fun z i => z i+g (i.val*δ),continuous_pi fun i => (continuous_apply i).add continuous_const⟩
    let test := f.compContinuous shift
    have um : Measurable U := measurable_pi_lambda _ fun i => coord _
    have ym : Measurable Y := measurable_pi_lambda _ (fun i => Finset.measurable_sum _ (fun k _ => by
      by_cases ki : k ≤ i <;> simp only [ki,if_true,if_false] <;> first | exact measurable_pi_apply k | exact measurable_const))
    have dp : 0<δ := div_pos rp (by exact_mod_cast np)
    have hr : (h:ℝ)=δ := Real.coe_toNNReal δ dp.le
    let t (i : Fin (N+1)) := ∑ k : Fin (N+1),if k ≤ i then (v k:ℝ) else 0
    have eq (i : Fin (N+1)) : t i=(i.val:ℝ)*h := by
      calc t i = ↑(∑ k : Fin (N+1),if k ≤ i then v k else 0 : NNReal) := by
                 rw [NNReal.coe_sum]
                 apply sum_congr rfl
                 intro k _
                 by_cases hk : k ≤ i <;> simp only [hk,if_pos,if_neg,not_false_eq_true,NNReal.coe_zero]
           _ = _ := by rw [show (∑ k : Fin (N+1),if k ≤ i then v k else 0)=(i.val:NNReal)*h from
                 uniform_increment_times h i,NNReal.coe_mul,NNReal.coe_natCast]
    have measureId : Q.map U=G.map Y := grid N np
    have observ : (∫ z,test (Y z) ∂G)=∫ w,test (U w) ∂Q := by
      rw [←integral_map ym.aemeasurable test.continuous.aestronglyMeasurable,←measureId,
        integral_map um.aemeasurable test.continuous.aestronglyMeasurable]
    have lim := physical_brownian_joint_mesh_weak c C q β cp qp βp βq β1 j d S ν dg growth degrees atoms X cap (N+1) v test
    change Tendsto (fun n => ∫ z,test (fun i => (d n*a n)⁻¹*ordinaryField (j n) (S n) (ν n) (t i*u n) z) ∂P n) atTop (𝓝 (∫ z,test (Y z) ∂G)) at lim
    simp only [eq,hr,observ] at lim
    exact lim
end GTAll.Prescribed
