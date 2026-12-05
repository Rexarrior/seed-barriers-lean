import GTAll.PrescribedBrownianInitialBuffer
import GTAll.PrescribedParabolicCutBounds
import GTAll.PrescribedBrownianGrowth
namespace GTAll.Prescribed
open Set Filter Topology Real MeasureTheory ProbabilityTheory GTAll.Path

/-- Strict positive infinite-horizon persistence at every positive height.
At a short deterministic cut the early path stays above a lower barrier
and ends high. The independent future parabolic increments have a finite
lower bound with positive probability. No survival probability or
independence of a random minimum is postulated. -/
theorem parabolic_survival_pos {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (B : ℝ → Ω → ℝ) (bm : ∀ t,Measurable (B t))
    (ct : ∀ᵐ ω ∂P,ContinuousOn (fun t => B t ω) (Ici 0))
    (law : ∀ T,0<T → P.map (B T)=gaussianReal 0 T.toNNReal)
    (gauss : ∀ T,0<T → ∀ t∈Icc 0 T,P.map (fun ω => B T ω-B t ω)=gaussianReal 0 (T-t).toNNReal)
    (future : ∀ T,0<T → ∀ t∈Icc 0 T,∀ (I : Type) [Fintype I] (s : I → ℝ), (∀ i,s i∈Icc 0 t) →
      IndepFun (fun ω i => B (s i) ω) (fun ω => B T ω-B t ω) P)
    (ind : ∀ T,(tp : 0<T) → IndepFun (fun ω (q : ℕ×ℕ) => B (mesh tp.le q.1 q.2).val ω)
      (fun ω (q : ℕ×ℕ×ℕ) => B (cutSampleTime T q) ω-B T ω) P)
    (x ℓ : ℝ) (xp : 0<x) : 0<parabolicSurvival P B x ℓ := by
  let T := x/(4*(|ℓ|+1))
  have tp : 0<T := by dsimp only [T]; positivity
  have fee : |ℓ| * T≤x/4 := by
    have eq : (|ℓ|+1)*T=x/4 := by dsimp only [T]; field_simp; ring
    exact (mul_le_mul_of_nonneg_right (by linarith : |ℓ|≤|ℓ|+1) tp.le).trans_eq eq
  have grow := gaussian_path_subquadratic P B bm ct law gauss future
  let R (ω : Ω) (q : ℕ×ℕ×ℕ) := B (cutSampleTime T q) ω-B T ω
  let gate (k : ℕ) := {f : ℕ×ℕ×ℕ → ℝ | ∀ q,-(k:ℝ)≤f q-ℓ*cutSampleTime T q+(cutSampleTime T q)^2/2}
  obtain ⟨k,gm,after,allRight⟩ := future_parabolic_buffer P B T ℓ tp.le (ct.and grow)
  let L (ω : Ω) (q : ℕ×ℕ) := B (mesh tp.le q.1 q.2).val ω
  let pre := {f : ℕ×ℕ → ℝ | (∀ q,-(x/4)≤f q) ∧ (k:ℝ)<f (0,1)}
  have pm : MeasurableSet pre := by
    change MeasurableSet ({f : ℕ×ℕ → ℝ | ∀ q,-(x/4)≤f q}∩{f | (k:ℝ)<f (0,1)})
    simp only [Set.setOf_forall]
    exact (MeasurableSet.iInter (fun q => measurableSet_le measurable_const (measurable_pi_apply q))).inter
      (measurableSet_lt measurable_const (measurable_pi_apply _))
  have stop : (mesh tp.le 0 1).val=T := congrArg Subtype.val (mesh_last tp.le 0)
  let N (t : ℝ) (ω : Ω) := -B t ω
  have inc t : (fun ω => N T ω-N t ω)=(fun ω => -(B T ω-B t ω)) := by funext ω; dsimp only [N]; ring
  have negFuture (t : ℝ) (ht : t∈Icc 0 T) (I : Type) [Fintype I] (s : I → ℝ) (times : ∀ i,s i∈Icc 0 t) :
      IndepFun (fun ω i => N (s i) ω) (fun ω => N T ω-N t ω) P := by
    rw [inc]
    exact (future T tp t ht I s times).comp (measurable_pi_lambda _ (fun i => (measurable_pi_apply i).neg)) measurable_neg
  have buffer := brownian_positive_initial_buffer P N (fun t => (bm t).neg) tp
    (ct.mono fun _ p => (p.mono fun _ h => h.1).neg)
    (negative_centered_gaussian P _ (bm T) _ (law T tp))
    (fun t ht => by rw [inc]; exact negative_centered_gaussian P _ ((bm T).sub (bm t)) _ (gauss T tp t ht))
    negFuture
    (x/4) (-(k:ℝ)) (by positivity)
  have before : 0<P.real (L ⁻¹' pre) := by
    apply buffer.trans_le (measureReal_mono ?_)
    rintro ω ⟨safe,high⟩
    refine ⟨fun q => ?_,?_⟩
    · have val := safe _ (mesh tp.le q.1 q.2).property
      change -B _ ω≤x/4 at val
      change -(x/4)≤B _ ω
      linarith only [val]
    · change (k:ℝ)<B (mesh tp.le 0 1).val ω
      rw [stop]
      exact neg_lt_neg_iff.mp high
  have joint := (ind T tp).measure_inter_preimage_eq_mul pre (gate k) pm gm
  change P ((L ⁻¹' pre)∩(R ⁻¹' gate k))=P (L ⁻¹' pre)*P (R ⁻¹' gate k) at joint
  have paid : 0<P.real ((L ⁻¹' pre)∩(R ⁻¹' gate k)) := by
    rw [measureReal_def,joint,ENNReal.toReal_mul]
    exact mul_pos before after
  rw [parabolicSurvival,if_pos xp]
  apply paid.trans_le
  apply ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_)
  filter_upwards [ct,allRight] with ω path right
  rintro ⟨beforeCut,afterCut⟩
  have low := (mesh_tests_lower_bound tp.le _ (path.mono fun _ h => h.1)).mp beforeCut.1
  have high := beforeCut.2
  change (k:ℝ)<B (mesh tp.le 0 1).val ω at high
  rw [stop] at high
  refine (show 0<x/2 by positivity).trans_le (le_csInf (nonempty_Ici.image _) ?_)
  rintro _ ⟨t,ht,rfl⟩
  rcases le_total t T with small|large
  · have slope := (mul_le_mul_of_nonneg_right (le_abs_self ℓ) ht).trans
        (mul_le_mul_of_nonneg_left small (abs_nonneg ℓ))
    have room := low t ⟨ht,small⟩
    linarith only [room,slope,fee,sq_nonneg t]
  · have tail := right afterCut t large
    linarith only [tail,high,xp]
end GTAll.Prescribed
