import GTAll.RetainedCenterExistence
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic

namespace GTAll.Quenched
open Set Filter Topology

private theorem min_interior {f : ℝ → ℝ} {H x l r : ℝ} (Hp : 0<H) (hx : x∈Icc 0 H)
    (mn : ∀ y∈Icc 0 H,f x≤f y) (left : HasDerivAt f l 0) (right : HasDerivAt f r H)
    (neg : l<0) (pos : 0<r) : x∈Ioo 0 H := by
  constructor
  · apply lt_of_le_of_ne hx.1
    intro e
    rw [←e] at mn
    apply (not_le_of_gt neg)
    apply ge_of_tendsto left.tendsto_slope_zero_right
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds Hp)] with u hu hu'
    change 0<u at hu
    simp only [zero_add,smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr hu.le) (sub_nonneg.mpr (mn u ⟨hu.le,hu'.le⟩))
  · apply lt_of_le_of_ne hx.2
    intro e
    rw [e] at mn
    apply (not_le_of_gt pos)
    apply le_of_tendsto right.tendsto_slope_zero_left
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (neg_lt_zero.mpr Hp))] with u hu hu'
    change u<0 at hu
    change -H<u at hu'
    simp only [smul_eq_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr hu.le)
      (sub_nonneg.mpr (mn (H+u) ⟨by linarith,by linarith⟩))

/-- Exact derivative in the real service rank for the retained polynomial. -/
theorem retained_queue_deriv (k M s b t h : ℝ) :
    HasDerivAt (retainedQueue k M s b t) (M*retainedMass s b t h*(s-t*h)-1) h := by
  have mass : HasDerivAt (retainedMass s b t) (s-t*h) h := by
    unfold retainedMass
    convert ((((hasDerivAt_id h).const_mul s).add_const b).sub
      ((((hasDerivAt_id h).pow 2).const_mul t).div_const 2)) using 1
    simp
    ring
  unfold retainedQueue
  convert (((((mass.pow 2).const_mul M).div_const 2).const_add k).sub
    (hasDerivAt_id h)) using 1
  simp
  ring

/-- Stationarity follows from the global minimum on the original closed
interval. The two endpoint-slope tests are paid with coefficients alone. -/
theorem retained_center_stationary {L M s γ t H k F : ℝ}
    (lp : 0<L) (Mp : 0<M) (sp : 0<s) (γp : 0≤γ) (_tp : 0≤t) (Hp : 0<H)
    (early : t*H≤s/2) (atLeft : M*(γ*(H/L))*s<1) (atRight : 1<M*(s*H/2)*(s/2))
    (center : RetainedCenter L M s γ t H k F) :
    F∈Ioo 0 H ∧ M*retainedMass s (γ*k) t F*(s-t*F)=1 := by
  let f := retainedQueue (L*k) M s (γ*k) t
  have cap : k≤H/L := by
    have z := center.2.2.1
    dsimp only [retainedQueue] at z
    apply (le_div_iff₀' lp).mpr
    linarith only [z,center.2.1.2,mul_nonneg Mp.le (sq_nonneg (retainedMass s (γ*k) t F))]
  have left : M*retainedMass s (γ*k) t 0*(s-t*0)-1<0 := by
    simp only [retainedMass,mul_zero,zero_pow (by decide : 2≠0),zero_div,zero_add,sub_zero]
    linarith only [atLeft,mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left cap γp) Mp.le) sp.le]
  have mass : s*H/2≤retainedMass s (γ*k) t H := by
    dsimp only [retainedMass]
    nlinarith only [mul_nonneg γp center.1,mul_le_mul_of_nonneg_right early Hp.le,
      mul_nonneg sp.le Hp.le]
  have right : 0<M*retainedMass s (γ*k) t H*(s-t*H)-1 := by
    have price := mul_le_mul (mul_le_mul_of_nonneg_left mass Mp.le)
      (show s/2≤s-t*H by linarith only [early]) (by positivity)
      (mul_nonneg Mp.le ((by positivity : 0≤s*H/2).trans mass))
    linarith only [price,atRight]
  have mn : ∀ y∈Icc 0 H,f F≤f y := fun y hy => center.2.2.1.trans_le (center.2.2.2 y hy)
  have interior := min_interior Hp center.2.1 mn (retained_queue_deriv _ _ _ _ _ 0)
    (retained_queue_deriv _ _ _ _ _ H) left right
  have localMin : IsLocalMin f F := (isMinOn_iff.mpr mn).isLocalMin
    (Icc_mem_nhds interior.1 interior.2)
  have eq := localMin.hasDerivAt_eq_zero (retained_queue_deriv _ _ _ _ _ F)
  exact ⟨interior,by linarith only [eq]⟩

end GTAll.Quenched
