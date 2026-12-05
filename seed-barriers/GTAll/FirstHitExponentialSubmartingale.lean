import GTAll.FirstHitCalendarMaximal
import GTAll.FirstHitQuadraticPartition
namespace GTAll.Clocks
open MeasureTheory Filter Real

theorem bounded_date_exponential_submartingale {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : Filtration NNReal m) (X : NNReal → Ω → ℝ) (mart : Martingale X f P)
    (bound : ∀ t,∃ b : ℝ,∀ w,|X t w|≤b) :
    Submartingale (fun t w => exp (X t w)) f P := by
  let Y := fun t w => exp (X t w)
  have ad : Adapted f Y := fun t => continuous_exp.comp_stronglyMeasurable (mart.adapted t)
  have yi (t) : Integrable (Y t) P := by
    obtain ⟨b,ub⟩ := bound t
    apply (integrable_const (exp b)).mono' ((ad t).mono (f.le t)).aestronglyMeasurable
    exact .of_forall fun w => (abs_of_pos (exp_pos _)).le.trans (exp_le_exp.mpr ((le_abs_self _).trans (ub w)))
  apply submartingale_of_setIntegral_le ad yi
  intro s t st E past
  have crossInt (u) : Integrable (Y s*X u) P := by
    obtain ⟨b,ub⟩ := bound s
    obtain ⟨c,uc⟩ := bound u
    apply (integrable_const (exp b*c)).mono' ((yi s).aestronglyMeasurable.mul (mart.integrable u).aestronglyMeasurable)
    apply Filter.Eventually.of_forall
    intro w
    change |exp (X s w)*X u w|≤_
    rw [abs_mul,abs_of_pos (exp_pos _)]
    exact mul_le_mul (exp_le_exp.mpr ((le_abs_self _).trans (ub w))) (uc w) (abs_nonneg _) (exp_pos _).le
  have cross : (∫ w in E,(Y s*X t) w ∂P)=∫ w in E,(Y s*X s) w ∂P := by
    rw [←setIntegral_condExp (f.le s) (crossInt t) past]
    exact integral_congr_ae (ae_restrict_of_ae ((condExp_mul_of_stronglyMeasurable_left (ad s) (crossInt t) (mart.integrable t)).trans
      (EventuallyEq.rfl.mul (mart.2 s t st))))
  have lower (w) : (Y s*X t) w-(Y s*X s) w+Y s w≤Y t w := by
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp (X t w-X s w)) (exp_pos (X s w)).le
    rw [←exp_add,add_sub_cancel] at h
    dsimp [Y];linarith only [h]
  have id : Integrable (fun w => (Y s*X t) w-(Y s*X s) w) P := (crossInt t).sub (crossInt s)
  have le := setIntegral_mono_on (id.add (yi s)).integrableOn (yi t).integrableOn (f.le s E past) (fun w _ => lower w)
  change (∫ w in E,((Y s*X t) w-(Y s*X s) w)+Y s w ∂P)≤_ at le
  rwa [integral_add id.integrableOn (yi s).integrableOn,integral_sub (crossInt t).integrableOn (crossInt s).integrableOn,cross,sub_self,zero_add] at le
end GTAll.Clocks
