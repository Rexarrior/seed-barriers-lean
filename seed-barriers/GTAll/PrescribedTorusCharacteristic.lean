import GTAll.AnnealedPeriodicTests
import Mathlib.Analysis.Fourier.AddCircleMulti
namespace GTAll.GaussianLimit
open Filter Topology MeasureTheory Complex Submodule Set UnitAddTorus Finset
open scoped Real
attribute [local instance] Real.fact_zero_lt_one

noncomputable def torusPoint {I : Type*} (T : ℝ) (x : I → ℝ) : UnitAddTorus I :=
  fun i => ((x i/T : ℝ) : UnitAddCircle)

private theorem torus_cont {I : Type*} (T : ℝ) : Continuous (torusPoint (I:=I) T) :=
  continuous_pi (fun i => (AddCircle.continuous_mk' (1:ℝ)).comp
    ((continuous_apply i : Continuous (fun x : I → ℝ => x i)).div_const T))

noncomputable def meshAverage {I : Type*} [Fintype I] (μ : Measure (I → ℝ))
    (T : ℝ) (f : C(UnitAddTorus I,ℂ)) := ∫ x,f (torusPoint T x) ∂μ

private theorem mesh_integrable {I : Type*} [Fintype I] (μ : Measure (I → ℝ)) [IsProbabilityMeasure μ]
    (T : ℝ) (f : C(UnitAddTorus I,ℂ)) : Integrable (fun x => f (torusPoint T x)) μ :=
  (integrable_const ‖f‖).mono' (f.continuous.comp (torus_cont T)).aestronglyMeasurable
    (.of_forall (fun x => f.norm_coe_le_norm (torusPoint T x)))

private theorem mesh_contraction {I : Type*} [Fintype I] (μ : Measure (I → ℝ)) [IsProbabilityMeasure μ]
    (T : ℝ) (f g : C(UnitAddTorus I,ℂ)) : dist (meshAverage μ T f) (meshAverage μ T g)≤dist f g := by
  simp only [dist_eq_norm,meshAverage]
  rw [←integral_sub (mesh_integrable μ T f) (mesh_integrable μ T g)]
  simpa only [measureReal_univ_eq_one,mul_one] using
    (norm_integral_le_of_norm_le_const (μ:=μ) (f:=fun x => f (torusPoint T x)-g (torusPoint T x))
      (.of_forall fun x => (f-g).norm_coe_le_norm (torusPoint T x)))

/-- On every finite periodic mesh, convergence of all real linear
characteristics implies convergence of every continuous joint test. -/
theorem torus_vector_test_limit {I J : Type*} [Fintype I] (l : Filter J)
    (μ : J → Measure (I → ℝ)) (ν : Measure (I → ℝ)) [∀ n,IsProbabilityMeasure (μ n)] [IsProbabilityMeasure ν]
    (cf : ∀ w : I → ℝ,Tendsto (fun n => ∫ x,Complex.exp (((∑ i,w i*x i:ℝ):ℂ)*Complex.I) ∂μ n) l
      (𝓝 (∫ x,Complex.exp (((∑ i,w i*x i:ℝ):ℂ)*Complex.I) ∂ν))) (T : ℝ) (f : C(UnitAddTorus I,ℂ)) :
    Tendsto (fun n => meshAverage (μ n) T f) l (𝓝 (meshAverage ν T f)) := by
  classical
  let good (g : C(UnitAddTorus I,ℂ)) := Tendsto (fun n => meshAverage (μ n) T g) l (𝓝 (meshAverage ν T g))
  let P := span ℂ (Set.range (mFourier (d:=I)))
  have character (k : I → ℤ) (x : I → ℝ) :
      mFourier k (torusPoint T x)=Complex.exp (((∑ i,(2*Real.pi*k i/T)*x i:ℝ):ℂ)*Complex.I) := by
    change (∏ i,fourier (k i) (((x i/T:ℝ):UnitAddCircle)))=_
    simp_rw [fourier_coe_apply]
    rw [←Complex.exp_sum]
    congr 1
    simp only [Complex.ofReal_sum,sum_mul]
    apply sum_congr rfl
    intro i _
    push_cast
    ring
  have test (g : C(UnitAddTorus I,ℂ)) (hg : g∈P) : good g := by
    induction hg using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨k,rfl⟩ := hz
      simpa only [good,meshAverage,character] using cf (fun i => 2*Real.pi*k i/T)
    | zero => simpa only [good,meshAverage,ContinuousMap.zero_apply,integral_zero] using (tendsto_const_nhds (x:=(0:ℂ)) (f:=l))
    | add a b _ _ ha hb =>
      have id (ρ : Measure (I → ℝ)) [IsProbabilityMeasure ρ] :
          meshAverage ρ T (a+b)=meshAverage ρ T a+meshAverage ρ T b :=
        integral_add (mesh_integrable ρ T a) (mesh_integrable ρ T b)
      simpa only [good,id] using ha.add hb
    | smul z a _ ha =>
      have id (ρ : Measure (I → ℝ)) : meshAverage ρ T (z • a)=z*meshAverage ρ T a := integral_const_mul z _
      simpa only [good,id] using (tendsto_const_nhds (x:=z)).mul ha
  have dense : f∈_root_.closure (P : Set C(UnitAddTorus I,ℂ)) := by
    rw [←Submodule.topologicalClosure_coe]
    change f∈(span ℂ (Set.range (mFourier (d:=I)))).topologicalClosure
    rw [span_mFourier_closure_eq_top]
    trivial
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  obtain ⟨g,hg,near⟩ := Metric.mem_closure_iff.mp dense (ε/4) (by positivity)
  filter_upwards [Metric.tendsto_nhds.mp (test g hg) (ε/4) (by positivity)] with n approx
  have a := mesh_contraction (μ n) T f g
  have b := mesh_contraction ν T g f
  rw [dist_comm g f] at b
  calc
    dist (meshAverage (μ n) T f) (meshAverage ν T f) ≤
        dist (meshAverage (μ n) T f) (meshAverage (μ n) T g)+
        dist (meshAverage (μ n) T g) (meshAverage ν T g)+dist (meshAverage ν T g) (meshAverage ν T f) :=
      (dist_triangle _ _ _).trans (add_le_add_right (dist_triangle _ _ _) _)
    _ < ε := by linarith only [a,b,near,approx,ep]
end GTAll.GaussianLimit
