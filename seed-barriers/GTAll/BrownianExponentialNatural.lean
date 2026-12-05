import GTAll.PrescribedFutureCoordinates
import GTAll.PrescribedGaussianPathTail
import GTAll.FirstHitCalendarMaximal
import Mathlib.Probability.Integration
namespace GTAll.Prescribed
open Real MeasureTheory ProbabilityTheory Set

theorem normalized_gaussian_tilt {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : Ω → ℝ) (v : NNReal) (law : P.map Y=gaussianReal 0 v) (θ : ℝ) :
    Integrable (fun w => exp (θ*Y w-v*θ^2/2)) P ∧ (∫ w,exp (θ*Y w-v*θ^2/2) ∂P)=1 := by
  have mg := mgf_gaussianReal law θ
  rw [zero_mul,zero_add] at mg
  have inte : Integrable (fun w => exp (θ*Y w)) P := by
    by_contra bad
    rw [show mgf Y P θ=0 from integral_undef bad] at mg
    exact (exp_pos _).ne' mg.symm
  simp_rw [sub_eq_add_neg,exp_add]
  refine ⟨inte.mul_const _,?_⟩
  rw [integral_mul_const,show (∫ w,exp (θ*Y w) ∂P)=_ from mg,←exp_add,add_neg_cancel,exp_zero]

theorem gaussian_exponential_natural_martingale {Ω : Type*} [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : NNReal → Ω → ℝ) (bm : ∀ t,Measurable (B t))
    (law : ∀ t,P.map (B t)=gaussianReal 0 t)
    (gauss : ∀ s t : NNReal,s≤t → P.map (fun w => B t w-B s w)=gaussianReal 0 (t-s))
    (future : ∀ s t : NNReal,s≤t → ∀ (E : Finset (Iic s)),
      IndepFun (fun w (i : E) => B i.val.val w) (fun w => B t w-B s w) P) (θ : ℝ) :
    Martingale (fun (t : NNReal) w => exp (θ*B t w-t*θ^2/2))
      (Filtration.natural B (fun t => (bm t).stronglyMeasurable)) P := by
  let F := Filtration.natural B (fun t => (bm t).stronglyMeasurable)
  let X := fun (t : NNReal) w => exp (θ*B t w-t*θ^2/2)
  have ad : Adapted F X := fun t => continuous_exp.comp_stronglyMeasurable
    ((stronglyMeasurable_const.mul (Filtration.adapted_natural (fun k => (bm k).stronglyMeasurable) t)).sub stronglyMeasurable_const)
  refine ⟨ad,?_⟩
  intro s t st
  let H := fun (w : Ω) (i : Iic s) => B i.val w
  let D := fun w => B t w-B s w
  let Z := fun w => exp (θ*D w-(t-s:NNReal)*θ^2/2)
  have dm : Measurable D := (bm t).sub (bm s)
  have indep := independent_future_of_finite_coordinates P H D (fun i => bm i.val) dm (future s t st)
  have pred : F s ≤ MeasurableSpace.comap H MeasurableSpace.pi := by
    apply iSup₂_le
    intro i hi
    have hm : @Measurable Ω (Iic s → ℝ) (MeasurableSpace.comap H MeasurableSpace.pi) MeasurableSpace.pi H := Measurable.of_comap_le le_rfl
    exact (show @Measurable Ω ℝ (MeasurableSpace.comap H MeasurableSpace.pi) _ (B i) from
      (measurable_pi_apply (⟨i,hi⟩ : Iic s)).comp hm).comap_le
  have idp := indep_of_indep_of_le_right indep.symm pred
  have zm : @Measurable Ω ℝ (MeasurableSpace.comap D inferInstance) _ Z :=
    ((measurable_const.mul (Measurable.of_comap_le le_rfl)).sub measurable_const).exp
  have unit := normalized_gaussian_tilt P D _ (gauss s t st) θ
  have prod : X s * Z=X t := by
    funext w
    change exp _*exp _=exp _
    rw [←exp_add,NNReal.coe_sub st]
    congr 1
    dsimp only [D]; ring
  have intX (u) : Integrable (X u) P := (normalized_gaussian_tilt P (B u) u (law u) θ).1
  apply Filter.EventuallyEq.symm
  apply ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (intX t)
    (fun _ _ _ => (intX s).integrableOn) _ (ad s).aestronglyMeasurable
  intro A past _
  let U := A.indicator (X s)
  have um : Measurable[F s] U := (ad s).measurable.indicator past
  have iz : IndepFun U Z P := indep_of_indep_of_le_right
    (indep_of_indep_of_le_left idp.symm um.comap_le) zm.comap_le
  have am := F.le s A past
  have fac := iz.integral_mul_of_integrable ((intX s).indicator am) unit.1
  have eq : U*Z=A.indicator (X t) := by
    funext w
    by_cases h : w∈A
    · simpa [U,h] using congrFun prod w
    · simp [U,h]
  rw [eq,integral_indicator am,show (∫ w,U w ∂P)=(∫ w in A,X s w ∂P) from integral_indicator am,
    show (∫ w,Z w ∂P)=1 from unit.2,mul_one] at fac
  exact fac.symm
end GTAll.Prescribed
