import GTAll.PrescribedTorusCharacteristic
import GTAll.ReferenceFilteredWeakLimit
namespace GTAll.GaussianLimit
open Filter Topology MeasureTheory Finset Set
open scoped BoundedContinuousFunction
attribute [local instance] Real.fact_zero_lt_one

private theorem mesh_extension {I : Type*} [Fintype I] {R : ℝ} (rp : 0<R)
    (f : (I → ℝ) →ᵇ ℂ) :
    ∃ g : C(UnitAddTorus I,ℂ),(∀ t,‖g t‖≤‖f‖) ∧ ∀ x,(∀ i,|x i|≤R) → g (torusPoint (4*R) x)=f x := by
  let h (v : ℝ) := min (1/2-v) (max v (-(1/2)-v))
  have cont : Continuous h := by dsimp only [h]; fun_prop
  have ends : h (-(1/2))=h (-(1/2)+1) := by norm_num [h]
  let a : C(UnitAddCircle,ℝ) := ⟨AddCircle.liftIco 1 (-(1/2)) h,AddCircle.liftIco_continuous ends cont.continuousOn⟩
  let F (t : UnitAddTorus I) (i : I) := (4*R)*a (t i)
  have fc : Continuous F := continuous_pi (fun i => continuous_const.mul (a.continuous.comp (continuous_apply i)))
  let g : C(UnitAddTorus I,ℂ) := ⟨fun t => f (F t),f.continuous.comp fc⟩
  refine ⟨g,fun t => f.norm_coe_le_norm (F t),?_⟩
  intro x hx
  apply congrArg f
  funext i
  let z := x i/(4*R)
  have den : 0<4*R := by positivity
  obtain ⟨lb,ub⟩ := abs_le.mp (hx i)
  have low : -(1/4:ℝ)≤z := (le_div_iff₀ den).mpr (by linarith only [lb])
  have high : z≤1/4 := (div_le_iff₀ den).mpr (by linarith only [ub])
  change (4*R)*AddCircle.liftIco 1 (-(1/2)) h (z:UnitAddCircle)=x i
  rw [AddCircle.liftIco_coe_apply (show z∈Ico (-(1/2):ℝ) (-(1/2)+1) from ⟨by linarith,by linarith⟩)]
  simp only [h,max_eq_left (by linarith only [low] : -(1/2)-z≤z),min_eq_right (by linarith only [high] : z≤1/2-z)]
  dsimp only [z]; field_simp

private theorem mesh_integral_tail {I : Type*} [Fintype I] (μ : ProbabilityMeasure (I → ℝ)) (R : ℝ)
    (f : (I → ℝ) →ᵇ ℂ) (g : C(UnitAddTorus I,ℂ)) (bound : ∀ x,‖g x‖≤‖f‖)
    (agree : ∀ x,(∀ i,|x i|≤R) → g (torusPoint (4*R) x)=f x) :
    dist (∫ x,f x ∂(μ : Measure (I → ℝ))) (meshAverage μ (4*R) g)≤(2*‖f‖)*(μ : Measure (I → ℝ)).real {x | ∃ i,R < |x i|} := by
  let E : Set (I → ℝ) := {x | ∃ i,R < |x i|}
  have ext : E=⋃ i : I,{x : I → ℝ | R < |x i|} := by ext x; simp [E]
  have hm : MeasurableSet E := by rw [ext]; exact MeasurableSet.iUnion (fun i => measurableSet_lt measurable_const ((measurable_pi_apply i).abs))
  let H := E.indicator (fun _ => 2*‖f‖)
  have intF : Integrable (fun x => f x) (μ : Measure (I → ℝ)) :=
    (integrable_const ‖f‖).mono' f.continuous.aestronglyMeasurable (.of_forall (fun x => f.norm_coe_le_norm x))
  have cont : Continuous (torusPoint (I:=I) (4*R)) :=
    continuous_pi (fun i => (AddCircle.continuous_mk' (1:ℝ)).comp
      ((continuous_apply i : Continuous (fun x : I → ℝ => x i)).div_const (4*R)))
  have intG : Integrable (fun x => g (torusPoint (4*R) x)) (μ : Measure (I → ℝ)) :=
    (integrable_const ‖f‖).mono' (g.continuous.comp cont).aestronglyMeasurable (.of_forall (fun x => bound (torusPoint (4*R) x)))
  have hp (x : I → ℝ) : ‖f x-g (torusPoint (4*R) x)‖≤H x := by
    by_cases ex : x∈E
    · rw [show H x=2*‖f‖ from indicator_of_mem ex _]
      exact (norm_sub_le _ _).trans (by linarith only [f.norm_coe_le_norm x,bound (torusPoint (4*R) x)])
    · have le : ∀ i,|x i|≤R := fun i => le_of_not_gt (fun ht => ex ⟨i,ht⟩)
      simp only [H,indicator_of_not_mem ex,agree x le,sub_self,norm_zero,le_refl]
  rw [dist_eq_norm,meshAverage,←integral_sub intF intG]
  have est := norm_integral_le_of_norm_le ((integrable_const (μ := (μ : Measure (I → ℝ))) (2*‖f‖)).indicator hm) (Filter.Eventually.of_forall hp)
  apply est.trans_eq
  simp [H,integral_indicator hm,setIntegral_const,smul_eq_mul,mul_comm,E]

/-- Joint weak convergence on ordinary finite Euclidean coordinate
spaces from all characteristic functions and tight boxes. The target
law may be singular and may have deterministic mesh coordinates. -/
theorem joint_weak_limit_of_tight_characteristics {I J : Type*} [Fintype I] (l : Filter J)
    (μ : J → ProbabilityMeasure (I → ℝ)) (ν : ProbabilityMeasure (I → ℝ))
    (cf : ∀ w : I → ℝ,Tendsto (fun n => ∫ x,Complex.exp (((∑ i,w i*x i:ℝ):ℂ)*Complex.I) ∂(μ n : Measure (I → ℝ))) l
      (𝓝 (∫ x,Complex.exp (((∑ i,w i*x i:ℝ):ℂ)*Complex.I) ∂(ν : Measure (I → ℝ)))))
    (tight : ∀ δ : ℝ,0<δ → ∃ R : ℝ,0<R ∧ (ν : Measure (I → ℝ)).real {x | ∃ i,R < |x i|}≤δ ∧
      ∀ᶠ n in l,(μ n : Measure (I → ℝ)).real {x | ∃ i,R < |x i|}≤δ) : Tendsto μ l (𝓝 ν) := by
  apply (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mpr
  intro f
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  let δ := ε/(8*(1+‖f‖))
  have dp : 0<δ := by dsimp only [δ]; positivity
  obtain ⟨R,rp,target,seq⟩ := tight δ dp
  obtain ⟨g,bound,agree⟩ := mesh_extension rp f
  have test := torus_vector_test_limit l (fun n => (μ n : Measure (I → ℝ))) (ν : Measure (I → ℝ)) cf (4*R) g
  have middle := Metric.tendsto_nhds.mp test (ε/4) (by positivity)
  have small : 2*‖f‖*δ≤ε/4 := by
    dsimp only [δ]
    have den : 0<8*(1+‖f‖) := by positivity
    rw [←mul_div_assoc]
    apply (div_le_iff₀ den).mpr
    nlinarith only [ep.le]
  have b := (mesh_integral_tail ν R f g bound agree).trans ((mul_le_mul_of_nonneg_left target (by positivity)).trans small)
  filter_upwards [seq,middle] with n tail m
  have a := (mesh_integral_tail (μ n) R f g bound agree).trans ((mul_le_mul_of_nonneg_left tail (by positivity)).trans small)
  have z := dist_triangle (∫ x,f x ∂(μ n : Measure (I → ℝ))) (meshAverage ν (4*R) g) (∫ x,f x ∂(ν : Measure (I → ℝ)))
  have q := dist_triangle (∫ x,f x ∂(μ n : Measure (I → ℝ))) (meshAverage (μ n) (4*R) g) (meshAverage ν (4*R) g)
  rw [dist_comm (meshAverage ν (4*R) g) _] at z
  linarith only [z,q,a,b,m,ep]
end GTAll.GaussianLimit
