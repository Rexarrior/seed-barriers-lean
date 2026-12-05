import GTAll.PrescribedSequentialScalingEvent
import GTAll.PrescribedWindowAllBudgets
import GTAll.PrescribedGlobalSurvival
namespace GTAll.Prescribed
open Set Filter Topology Real MeasureTheory ProbabilityTheory GTAll.GaussianLimit

/-- The positive diverging-parameter limit of the Brownian persistence
function, uniformly over all real cuts. This statement concerns the
Brownian half-line probability itself and permits any diverging parameter
sequence, independently of a graph sequence. -/
theorem brownian_sequential_uniform_normal_window {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (B : ℝ → Ω → ℝ) (bm : ∀ t,Measurable (B t))
    (ct : ∀ᵐ ω ∂P,ContinuousOn (fun t => B t ω) (Ici 0))
    (law : ∀ T,0<T → P.map (B T)=gaussianReal 0 T.toNNReal)
    (gauss : ∀ T,0<T → ∀ t∈Icc 0 T,P.map (fun ω => B T ω-B t ω)=gaussianReal 0 (T-t).toNNReal)
    (future : ∀ T,0<T → ∀ t∈Icc 0 T,∀ (I : Type) [Fintype I] (s : I → ℝ), (∀ i,s i∈Icc 0 t) →
      IndepFun (fun ω i => B (s i) ω) (fun ω => B T ω-B t ω) P)
    (joints : ∀ (m : ℕ) (v : Fin m → NNReal),
      P.map (fun ω (i : Fin m) => B (∑ k : Fin m, (if k ≤ i then (v k:ℝ) else 0)) ω)=
      (Measure.pi (fun k => gaussianReal 0 (v k))).map
        (fun z (i : Fin m) => ∑ k : Fin m, (if k ≤ i then z k else 0)))
    (l : ℕ → ℝ) (grow : Tendsto l atTop atTop) :
    ∀ ε>0,∀ᶠ n in atTop,∀ t : ℝ,
      |parabolicSurvival P B ((l n)^2/2+t*sqrt (l n)) (l n)-standardCDF t|<ε := by
  let height n (t : ℝ) := (l n)^2/2+t*sqrt (l n)
  let F n t := parabolicSurvival P B (height n t) (l n)
  have paths := ct.and (gaussian_path_subquadratic P B bm ct law gauss future)
  have prob n t : F n t∈Icc 0 1 := by
    unfold F parabolicSurvival
    split
    · exact ⟨measureReal_nonneg,measureReal_le_one⟩
    · exact ⟨le_rfl,zero_le_one⟩
  refine uniform_gaussian_cut F ?_ prob ?_
  · intro n s t le
    have inc : height n s≤height n t := add_le_add_left (mul_le_mul_of_nonneg_right le (sqrt_nonneg _)) _
    by_cases p : 0<height n s
    · have hi := p.trans_le inc
      simp only [F,parabolicSurvival,if_pos p,if_pos hi]
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro ω alive
      apply positive_minimum_mono nonempty_Ici (Subset.rfl) _ alive
      intro r _
      dsimp only
      exact add_le_add_right (sub_le_sub_right (add_le_add_right inc _) _) _
    · simpa only [F,parabolicSurvival,if_neg p] using (prob n t).1
  · intro t
    have right := (brownian_penalized_threshold_limit P B bm ct law gauss future t).comp grow
    apply right.congr'
    filter_upwards [grow.eventually_ge_atTop 1,grow.eventually_gt_atTop (2*|t|)] with n big above
    have lp := zero_lt_one.trans_le big
    have small : sqrt (l n)≤l n := by
      have s := sq_sqrt lp.le
      nlinarith only [s,sq_nonneg (sqrt (l n)-1),big]
    have bound := mul_le_mul_of_nonneg_left small (abs_nonneg t)
    have lin := mul_le_mul_of_nonneg_right (neg_abs_le t) (sqrt_nonneg (l n))
    have quad := mul_lt_mul_of_pos_right above lp
    have hp : 0<height n t := by dsimp only [height]; nlinarith only [bound,lin,quad]
    exact (original_sequential_scaling_event P B bm paths joints (l n) t lp hp).symm
end GTAll.Prescribed
