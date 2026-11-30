import GTAll.AnnealedPeriodicTests

namespace GTAll.GaussianLimit
open MeasureTheory Real Set
open scoped BoundedContinuousFunction

/-- A bounded continuous complex test on [-R,R] extends periodically,
retaining the same norm bound. The folded coordinate sends both ends of
[-2R,2R] to zero and equals the identity on the inner interval. -/
theorem periodic_extension {R : ℝ} (rp : 0<R) (f : ℝ →ᵇ ℂ) :
    ∃ g : C(AddCircle (4*R),ℂ),
      (∀ x : AddCircle (4*R),‖g x‖≤‖f‖) ∧
      ∀ x : ℝ,|x|≤R → g (x : AddCircle (4*R))=f x := by
  letI : Fact (0<4*R) := ⟨by positivity⟩
  let h := fun x : ℝ => min (2*R-x) (max x (-(2*R)-x))
  let u := fun x : ℝ => f (h x)
  have hc : Continuous h := by dsimp only [h]; fun_prop
  have uc : Continuous u := f.continuous.comp hc
  have hleft : h (-(2*R))=0 := by
    dsimp only [h]
    rw [sub_self,max_eq_right (by linarith),min_eq_right (by linarith)]
  have hright : h (-(2*R)+4*R)=0 := by
    have heq : -(2*R)+4*R=2*R := by ring
    dsimp only [h]
    rw [heq,sub_self,max_eq_left (by linarith),min_eq_left (by linarith)]
  have ends : u (-(2*R))=u (-(2*R)+4*R) := by dsimp only [u]; rw [hleft,hright]
  let g : C(AddCircle (4*R),ℂ) := ⟨AddCircle.liftIco (4*R) (-(2*R)) u,AddCircle.liftIco_continuous ends uc.continuousOn⟩
  refine ⟨g,fun x => f.norm_coe_le_norm _,?_⟩
  intro x hx
  obtain ⟨xmin,xmax⟩ := abs_le.mp hx
  change AddCircle.liftIco (4*R) (-(2*R)) u (x : AddCircle (4*R))=f x
  rw [AddCircle.liftIco_coe_apply (show x∈Ico (-(2*R)) (-(2*R)+4*R) from ⟨by linarith,by linarith⟩)]
  dsimp only [u,h]
  rw [max_eq_left (by linarith),min_eq_right (by linarith)]

theorem periodic_integral_tail {T R : ℝ} [Fact (0<T)] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (f : ℝ →ᵇ ℂ) (g : C(AddCircle T,ℂ)) (bound : ∀ x,‖g x‖≤‖f‖)
    (agree : ∀ x : ℝ,|x|≤R → g (x : AddCircle T)=f x) :
    dist (∫ x,f x ∂μ) (periodicAverage μ g)≤(2*‖f‖)*μ.real {x : ℝ | R< |x|} := by
  let E := {x : ℝ | R< |x|}
  have hm : MeasurableSet E := isOpen_lt continuous_const continuous_abs |>.measurableSet
  let H := E.indicator (fun _ : ℝ => 2*‖f‖)
  have intF : Integrable (fun x => f x) μ :=
    (integrable_const ‖f‖).mono' f.continuous.aestronglyMeasurable (.of_forall fun x => f.norm_coe_le_norm x)
  have hp : ∀ x : ℝ,‖f x-g (x : AddCircle T)‖≤H x := by
    intro x
    by_cases h : x∈E
    · rw [show H x=2*‖f‖ from Set.indicator_of_mem h _]
      exact (norm_sub_le _ _).trans (by linarith only [f.norm_coe_le_norm x,bound (x : AddCircle T)])
    · have le : |x|≤R := le_of_not_gt h
      simp only [H,Set.indicator_of_not_mem h,agree x le,sub_self,norm_zero,le_refl]
  rw [dist_eq_norm,periodicAverage,←integral_sub intF (periodic_integrable μ g)]
  have est := norm_integral_le_of_norm_le ((integrable_const (μ:=μ) (2*‖f‖)).indicator hm) (Filter.Eventually.of_forall hp)
  apply est.trans_eq
  rw [integral_indicator hm,setIntegral_const,smul_eq_mul,mul_comm]

end GTAll.GaussianLimit
