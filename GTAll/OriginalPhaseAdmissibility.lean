import GTAll.DeadlineStationaryCurve
import GTAll.RetainedCenterExistence
import GTAll.DeadlineUniformGrowth

namespace GTAll.Service
open GTAll.Quenched Finset Filter Topology Real
set_option maxHeartbeats 650000

/-- A real stationary zero with a sufficiently small coefficient has
positive floored cap. The original deadline sum is nonnegative even
when its terminal floor is zero. -/
theorem phase_cap_and_time {L M s γ t k F H ℓ J Δ T : ℝ}
    (center : RetainedCenter L M s γ t H k F)
    (stat : M*retainedMass s (γ*k) t F*(s-t*F)=1)
    (Mn : 0≤M) (sl : 0≤s-t*F) (upper : M*(s-t*F)≤1/2)
    (large : 3≤ℓ) (cap : 2≤T) (jn : 0≤J) (dn : 0≤Δ) :
    0<⌊(1-4/ℓ^2)*min (retainedMass s (γ*k) t F) T⌋₊ ∧
      0≤∑ i∈range ⌊F-J*Δ⌋₊,(retainedQueue (L*k) M s (γ*k) t i)⁻¹ := by
  let m := retainedMass s (γ*k) t F
  have unit : (M*(s-t*F))*m=1 := by dsimp only [m]; linarith only [stat]
  have factor : 0≤M*(s-t*F) := mul_nonneg Mn sl
  have mass : 2≤m := by
    by_contra! low
    have pp : 0<M*(s-t*F) := lt_of_le_of_ne factor (fun e => by rw [←e,zero_mul] at unit; norm_num at unit)
    linarith only [mul_lt_mul_of_pos_left low pp,upper,unit]
  have den : 0<ℓ^2 := by nlinarith only [large,sq_nonneg (ℓ-3)]
  have half : 1/2≤1-4/ℓ^2 := by
    have h : 4/ℓ^2≤1/2 := (div_le_iff₀ den).mpr (by nlinarith only [large,sq_nonneg (ℓ-3)])
    linarith only [h]
  constructor
  · apply Nat.floor_pos.mpr
    change 1≤(1-4/ℓ^2)*min m T
    calc 1 = (1/2:ℝ)*2 := by norm_num
         _ ≤ _ := mul_le_mul half (le_min mass cap) (by norm_num) (by linarith only [half])
  · apply sum_nonneg
    intro i hi
    have fr := (Nat.floor_mono (sub_le_self F (mul_nonneg jn dn)))
    have bound : i≤⌊F⌋₊ := (mem_range.mp hi).le.trans fr
    have rank : (i:ℝ)≤H := (Nat.cast_le.mpr bound).trans ((Nat.floor_le center.2.1.1).trans center.2.1.2)
    exact inv_nonneg.mpr (center.2.2.2 i ⟨Nat.cast_nonneg _,rank⟩)

/-- The small derivative and the minimum of the two caps are paid
uniformly before any graph or seed set is selected. -/
theorem phase_admissibility_scales {d : ℕ → ℝ} {c hi : ℝ} (cp : 0<c) (hip : 0<hi)
    (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop,∀ q M₂ slope : ℝ,0<q → q≤1 → 0≤M₂ → M₂≤n → slope≤hi*d n →
      M₂*(d n/n)^2*slope≤1/2 ∧ 2≤c*n/(q*(d n)^3) := by
  have small := (deadline_mask_small_terms 0 pos lower upper).2 3 (by decide)
  simp only [pow_zero,mul_one] at small
  filter_upwards [pos,eventually_gt_atTop (0:ℕ),small.eventually (gt_mem_nhds (by positivity : 0<1/(2*hi))),
    small.eventually (gt_mem_nhds (half_pos cp))] with n dp nz fee cap
  intro q M₂ slope qp q1 Mn count sl
  have np : 0<(n:ℝ) := by exact_mod_cast nz
  constructor
  · calc M₂*(d n/n)^2*slope ≤ M₂*(d n/n)^2*(hi*d n) :=
           mul_le_mul_of_nonneg_left sl (mul_nonneg Mn (sq_nonneg _))
         _ ≤ n*(d n/n)^2*(hi*d n) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right count (sq_nonneg _)) (mul_nonneg hip.le dp.le)
         _ = hi*((d n)^3/n) := by field_simp [np.ne']; ring
         _ ≤ 1/2 := (mul_le_mul_of_nonneg_left fee.le hip.le).trans_eq (by field_simp; ring)
  · apply (le_div_iff₀ (mul_pos qp (pow_pos dp 3))).mpr
    have cut := (div_lt_iff₀ np).mp cap
    have qcut := mul_le_of_le_one_left (pow_nonneg dp.le 3) q1
    linarith only [cut,qcut]

end GTAll.Service
