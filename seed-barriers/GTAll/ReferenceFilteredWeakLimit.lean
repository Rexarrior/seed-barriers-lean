import GTAll.AnnealedGaussianTail
import GTAll.ReferenceWeightedSecondMoment
import GTAll.ReferenceFilterGaussianProduct

namespace GTAll.GaussianLimit
open MeasureTheory Filter Topology Complex Submodule ProbabilityTheory Set Real
open scoped Real
open scoped BoundedContinuousFunction

theorem filtered_periodic_test_limit {I : Type*} (l : Filter I) {T : ℝ} [Fact (0<T)] (μ : I → Measure ℝ) (ν : Measure ℝ)
    [∀ n,IsProbabilityMeasure (μ n)] [IsProbabilityMeasure ν]
    (chars : ∀ t : ℝ,Tendsto (fun n => charFun (μ n) t) l (𝓝 (charFun ν t)))
    (f : C(AddCircle T,ℂ)) :
    Tendsto (fun n => periodicAverage (μ n) f) l (𝓝 (periodicAverage ν f)) := by
  let good := fun g : C(AddCircle T,ℂ) =>
    Tendsto (fun n => periodicAverage (μ n) g) l (𝓝 (periodicAverage ν g))
  let P := span ℂ (Set.range (@fourier T))
  have test (g : C(AddCircle T,ℂ)) (hg : g∈P) : good g := by
    induction hg using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j,rfl⟩ := hz
      simpa only [good,periodic_fourier_average] using chars (2*Real.pi*j/T)
    | zero =>
      simpa only [good,periodicAverage,ContinuousMap.zero_apply,integral_zero] using
        (tendsto_const_nhds (x:=(0:ℂ)) (f:=l))
    | add a b _ _ ha hb =>
      have eq (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
          periodicAverage ρ (a+b)=periodicAverage ρ a+periodicAverage ρ b :=
        integral_add (periodic_integrable ρ a) (periodic_integrable ρ b)
      simpa only [good,eq] using ha.add hb
    | smul z a _ ha =>
      have eq (ρ : Measure ℝ) : periodicAverage ρ (z • a)=z*periodicAverage ρ a := by
        exact integral_const_mul z _
      simpa only [good,eq] using (tendsto_const_nhds (x:=z)).mul ha
  have dense : f∈_root_.closure (P : Set C(AddCircle T,ℂ)) := by
    rw [←Submodule.topologicalClosure_coe]
    change f∈(span ℂ (Set.range (@fourier T))).topologicalClosure
    rw [span_fourier_closure_eq_top]
    trivial
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  obtain ⟨g,hg,near⟩ := Metric.mem_closure_iff.mp dense (ε/4) (by positivity)
  have limit := Metric.tendsto_nhds.mp (test g hg) (ε/4) (by positivity)
  filter_upwards [limit] with n approx
  have a := periodic_contraction (μ n) f g
  have b := periodic_contraction ν g f
  rw [dist_comm g f] at b
  calc
    dist (periodicAverage (μ n) f) (periodicAverage ν f) ≤
        dist (periodicAverage (μ n) f) (periodicAverage (μ n) g)+
        dist (periodicAverage (μ n) g) (periodicAverage ν g)+
        dist (periodicAverage ν g) (periodicAverage ν f) :=
      (dist_triangle _ _ _).trans (add_le_add_right (dist_triangle _ _ _) _)
    _ < ε := by linarith only [a,b,near,approx,ep]

theorem filtered_weak_limit_of_tight_characteristics {I : Type*} (l : Filter I) (μ : I → ProbabilityMeasure ℝ) (ν : ProbabilityMeasure ℝ)
    (chars : ∀ t,Tendsto (fun n => charFun (μ n : Measure ℝ) t) l (𝓝 (charFun (ν : Measure ℝ) t)))
    (tight : ∀ δ : ℝ,0<δ → ∃ R : ℝ,0<R ∧ (ν : Measure ℝ).real {x : ℝ | R< |x|}≤δ ∧
      ∀ᶠ n in l,(μ n : Measure ℝ).real {x : ℝ | R< |x|}≤δ) :
    Tendsto μ l (𝓝 ν) := by
  apply (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mpr
  intro f
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  let δ := ε/(8*(1+‖f‖))
  have dp : 0<δ := by dsimp only [δ]; positivity
  obtain ⟨R,rp,target,seq⟩ := tight δ dp
  letI : Fact (0<4*R) := ⟨by positivity⟩
  obtain ⟨g,bound,agree⟩ := periodic_extension rp f
  have test := filtered_periodic_test_limit l (fun n => (μ n : Measure ℝ)) (ν : Measure ℝ) chars g
  have middle := Metric.tendsto_nhds.mp test (ε/4) (by positivity)
  have small : 2*‖f‖*δ≤ε/4 := by
    dsimp only [δ]
    have den : 0<8*(1+‖f‖) := by positivity
    rw [←mul_div_assoc]
    apply (div_le_iff₀ den).mpr
    nlinarith only [ep.le]
  have v := (periodic_integral_tail (ν : Measure ℝ) f g bound agree).trans
    ((mul_le_mul_of_nonneg_left target (by positivity)).trans small)
  filter_upwards [seq,middle] with n tail m
  have u := (periodic_integral_tail (μ n : Measure ℝ) f g bound agree).trans
    ((mul_le_mul_of_nonneg_left tail (by positivity)).trans small)
  have z := dist_triangle (∫ x,f x ∂(μ n : Measure ℝ)) (periodicAverage (ν : Measure ℝ) g) (∫ x,f x ∂(ν : Measure ℝ))
  have y := dist_triangle (∫ x,f x ∂(μ n : Measure ℝ)) (periodicAverage (μ n : Measure ℝ) g) (periodicAverage (ν : Measure ℝ) g)
  rw [dist_comm (∫ x,f x ∂(ν : Measure ℝ)) _] at v
  linarith only [u,m,v,z,y,ep]

theorem filtered_weak_limit_of_bounded_moments {I : Type*} (l : Filter I) (μ : I → ProbabilityMeasure ℝ) (ν : ProbabilityMeasure ℝ)
    (chars : ∀ t,Tendsto (fun n => charFun (μ n : Measure ℝ) t) l (𝓝 (charFun (ν : Measure ℝ) t)))
    (B : ℝ) (bp : 0≤B) (mom : ∀ᶠ n in l, Integrable (fun x : ℝ => x^2) (μ n : Measure ℝ) ∧
      (∫ x : ℝ,x^2 ∂(μ n : Measure ℝ))≤B) : Tendsto μ l (𝓝 ν) := by
  apply filtered_weak_limit_of_tight_characteristics l μ ν chars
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

theorem filtered_gaussian_upper_tail_limit {I : Type*} (l : Filter I) (μ : I → ProbabilityMeasure ℝ) {c : ℝ} (cp : 0<c)
    (chars : ∀ t : ℝ,Tendsto (fun n => charFun (μ n : Measure ℝ) t) l
      (𝓝 (Complex.exp (-((c*t^2:ℝ):ℂ)/2))))
    (B : ℝ) (bp : 0≤B) (mom : ∀ᶠ n in l, Integrable (fun x : ℝ => x^2) (μ n : Measure ℝ) ∧
      (∫ x : ℝ,x^2 ∂(μ n : Measure ℝ))≤B) (x : ℝ) :
    Tendsto (fun n => (μ n : Measure ℝ).real (Ici (-x))) l (𝓝 (standardCDF (x/sqrt c))) := by
  let v : NNReal := ⟨c,cp.le⟩
  let ν : ProbabilityMeasure ℝ := ⟨gaussianReal 0 v,inferInstance⟩
  have cv (t : ℝ) : charFun (ν : Measure ℝ) t=Complex.exp (-((c*t^2:ℝ):ℂ)/2) := by
    change charFun (gaussianReal 0 v) t=_
    rw [charFun_gaussianReal]
    push_cast
    congr 1
    simp [v,neg_div]
  have lim := filtered_weak_limit_of_bounded_moments l μ ν (fun t => (cv t).symm ▸ chars t) B bp mom
  have ac := gaussianReal_absolutelyContinuous (0:ℝ) (show v≠0 from fun hv => cp.ne' (congrArg NNReal.toReal hv))
  have nul : (ν : Measure ℝ) (frontier (Ici (-x)))=0 := by
    rw [frontier_Ici]
    exact ac (measure_singleton (-x))
  have tail := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' lim nul
  have r := (ENNReal.tendsto_toReal (measure_ne_top (ν : Measure ℝ) _)).comp tail
  exact (centered_gaussian_tail cp x) ▸ r

/-- Both characteristic functions and continuity-set probabilities for a
changing product of centered Bernoulli weights on a probability filter. -/
theorem filtered_bernoulli_reference_limits {T : Type*} (l : Filter T) (I : T → Type*)
    [∀ i,Fintype (I i)] (b : ∀ i,I i → Measure Bool) [∀ i j,IsProbabilityMeasure (b i j)]
    (a : ∀ i,I i → ℝ) {c : ℝ} (cp : 0<c)
    (small : ∀ δ>0,∀ᶠ i in l,∀ j,|a i j|≤δ)
    (var : Tendsto (fun i => ∑ j,(b i j).real {true}*(1-(b i j).real {true})*(a i j)^2) l (𝓝 c)) :
    let P i := (Measure.pi (b i)).map (weightedBernoulli (b i) (a i))
    (∀ t : ℝ,Tendsto (fun i => charFun (P i) t) l (𝓝 (Complex.exp (-((c*t^2:ℝ):ℂ)/2)))) ∧
    (∀ x : ℝ,Tendsto (fun i => (P i).real (Ici (-x))) l (𝓝 (standardCDF (x/sqrt c)))) ∧
    ∀ f : ℝ →ᵇ ℝ,Tendsto (fun i => ∫ z,f z ∂P i) l (𝓝 (∫ z,f z ∂gaussianReal 0 ⟨c,cp.le⟩)) := by
  intro P
  have chars := filtered_conditional_gaussian l I b a small var
  refine ⟨chars,?_⟩
  letI (i : T) : IsProbabilityMeasure (P i) := isProbabilityMeasure_map (measurable_of_countable _).aemeasurable
  let μ (i : T) : ProbabilityMeasure ℝ := ⟨P i,inferInstance⟩
  have moment : ∀ᶠ i in l,Integrable (fun x : ℝ => x^2) (P i) ∧ (∫ x : ℝ,x^2 ∂P i)≤c+1 := by
    filter_upwards [var.eventually (gt_mem_nhds (lt_add_one c))] with i bound
    have row := weighted_bernoulli_second_moment (b i) (a i)
    exact ⟨row.1,row.2.le.trans bound.le⟩
  refine ⟨fun x => filtered_gaussian_upper_tail_limit l μ cp chars (c+1) (by positivity) moment x,?_⟩
  let v : NNReal := ⟨c,cp.le⟩
  let ν : ProbabilityMeasure ℝ := ⟨gaussianReal 0 v,inferInstance⟩
  have cv (t : ℝ) : charFun (ν : Measure ℝ) t=Complex.exp (-((c*t^2:ℝ):ℂ)/2) := by
    change charFun (gaussianReal 0 v) t=_
    rw [charFun_gaussianReal]
    push_cast
    congr 1
    simp [v,neg_div]
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (filtered_weak_limit_of_bounded_moments l μ ν (fun t => (cv t).symm ▸ chars t) (c+1) (by positivity) moment)

end GTAll.GaussianLimit
