import GTAll.QueueTruncatedRank
import GTAll.PathCopies

namespace GTAll.Quenched
open MeasureTheory Real GTAll.Path

/-- Integration of the running physical remainder. The tail is charged just
once, and every moment on the right is unrestricted over the unrevealed bits. -/
theorem integrate_frozen_queue_moments {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (bad : Set Ω)
    (X A H Z : Ω → ℝ) (u v b e a s t : ℝ) {w : ℝ} (wp : 0<w)
    (xn : ∀ x,0≤X x) (an : ∀ x,0≤A x) (hn : ∀ x,0≤H x)
    (un : 0≤u) (vn : 0≤v) (bn : 0≤b) (en : 0≤e)
    (av : (∫ x,(A x)^2 ∂P)≤a) (hv : (∫ x,H x ∂P)≤s) (zv : (∫ x,(Z x)^2 ∂P)≤t)
    (bounds : ∀ x∉bad,X x≤u+A x+H x+v+b*(e+(Z x)^2)) :
    (∫ x,min 1 (X x/w) ∂P)≤P.real bad+(u+sqrt a+s+v+b*(e+t))/w := by
  let Y (x : Ω) := u+A x+H x+v+b*(e+(Z x)^2)
  have nn (x : Ω) : 0≤Y x :=
    add_nonneg (add_nonneg (add_nonneg (add_nonneg un (an x)) (hn x)) vn)
      (mul_nonneg bn (add_nonneg en (sq_nonneg _)))
  have lp : MemLp A 2 P :=
    (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).mpr Integrable.of_finite
  have pay : (∫ x,A x ∂P)≤sqrt a :=
    (le_sqrt (integral_nonneg an) ((integral_nonneg (fun x => sq_nonneg (A x))).trans av)).mpr ((square_integral A lp).trans av)
  have iy : (∫ x,Y x ∂P)=u+(∫ x,A x ∂P)+(∫ x,H x ∂P)+v+b*(e+(∫ x,(Z x)^2 ∂P)) := by
    simp only [Y,integral_add Integrable.of_finite Integrable.of_finite,integral_const_mul,integral_const,
      measureReal_univ_eq_one,one_smul]
  apply (truncated_rank_expectation P bad MeasurableSet.of_discrete X Y wp xn nn Integrable.of_finite bounds).trans
  apply add_le_add_left
  apply div_le_div_of_nonneg_right _ wp.le
  rw [iy]
  exact add_le_add (add_le_add_right (add_le_add (add_le_add_left pay u) hv) v)
    (mul_le_mul_of_nonneg_left (add_le_add_left zv e) bn)

end GTAll.Quenched
