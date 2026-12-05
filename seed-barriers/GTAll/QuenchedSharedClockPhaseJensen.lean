import GTAll.PrivateAverage
import Mathlib.MeasureTheory.Integral.Prod
namespace GTAll.Quenched
open MeasureTheory ProbabilityTheory Filter

/-- Conditional Jensen at every numerical clock vector, integrated on the
same one-copy product law. The private coordinate may include exact seeds,
untouched graph edges and completing bits. -/
theorem shared_clock_phase_jensen {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    (P : Measure X) (η : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure η]
    (F H : X × Ω → ℂ) (fm : Measurable F) (hm : Measurable H)
    (fb : ∀ z,‖F z‖≤1) (hb : ∀ z,‖H z‖≤1) :
    (∫ ω,‖(∫ x,F (x,ω) ∂P)-(∫ x,H (x,ω) ∂P)‖^2 ∂η)≤∫ z,‖F z-H z‖^2 ∂P.prod η := by
  let D (z : X × Ω) := F z-H z
  let J (ω : Ω) := ∫ x,D (x,ω) ∂P
  have dm : Measurable D := fm.sub hm
  have db (z) : ‖D z‖≤2 := (norm_sub_le ..).trans ((add_le_add (fb z) (hb z)).trans_eq (by norm_num))
  have point (ω) : ‖J ω‖^2≤∫ x,‖D (x,ω)‖^2 ∂P := by
    have lp : MemLp (fun x => ‖D (x,ω)‖) 2 P := MemLp.of_bound (dm.norm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable 2
      (.of_forall fun x => (Real.norm_of_nonneg (norm_nonneg _)).le.trans (db (x,ω)))
    have sq := variance_nonneg (fun x => ‖D (x,ω)‖) P
    rw [variance_def' lp] at sq
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2).trans (sub_nonneg.mp sq)
  have bd : Integrable (fun z => ‖D z‖^2) (P.prod η) := (integrable_const (4:ℝ)).mono'
    (dm.norm.pow_const 2).aestronglyMeasurable (.of_forall fun z => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact (pow_le_pow_left₀ (norm_nonneg _) (db z) 2).trans_eq (by norm_num))
  have mj : Measurable J := (dm.stronglyMeasurable.integral_prod_left').measurable
  have pω (ω) : ‖J ω‖≤2 := (norm_integral_le_integral_norm _).trans
    ((integral_mono (show Integrable (fun x => ‖D (x,ω)‖) P from
      (integrable_const (2:ℝ)).mono' (dm.norm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        (.of_forall fun x => (Real.norm_of_nonneg (norm_nonneg _)).le.trans (db _))) (integrable_const 2)
      (fun x => db (x,ω))).trans_eq (by simp))
  have ij : Integrable (fun ω => ‖J ω‖^2) η := (integrable_const (4:ℝ)).mono'
    (mj.norm.pow_const 2).aestronglyMeasurable (.of_forall fun ω => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact (pow_le_pow_left₀ (norm_nonneg _) (pω ω) 2).trans_eq (by norm_num))
  have integral (G : X × Ω → ℂ) (mg : Measurable G) (bg : ∀ z,‖G z‖≤1) (ω : Ω) :
      Integrable (fun x => G (x,ω)) P := (integrable_const (1:ℝ)).mono'
        (mg.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable (.of_forall fun _ => bg _)
  have diff (ω) : (∫ x,F (x,ω) ∂P)-(∫ x,H (x,ω) ∂P)=J ω := (integral_sub (integral F fm fb ω) (integral H hm hb ω)).symm
  simp_rw [diff]
  rw [integral_prod_symm _ bd]
  exact integral_mono ij bd.swap.integral_prod_left point
end GTAll.Quenched
