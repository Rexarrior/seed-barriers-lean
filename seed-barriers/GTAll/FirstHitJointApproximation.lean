import GTAll.FirstHitVolterraError
import GTAll.FirstHitIndependentRows
namespace GTAll.Clocks
open MeasureTheory Set Finset Filter Real Topology
open Classical

/-- A measurable integrable upper bound for the supremum error on a full
calendar compact, for the actual product field conditional on any seed set. -/
theorem original_first_hit_uniform_approximation {n : ℕ} (j : Fin n → ℕ) (seed : Finset (Fin n))
    (ν : Measure ℕ) [IsProbabilityMeasure ν] (r : NNReal) {G : ℝ} (gp : 0<G) :
    let q := ν.real {1}
    let P := Measure.pi fun i => clockRowLaw (j i) ν
    let T := Finset.univ \ seed
    ∃ H : (∀ i,(Fin (j i) → ℝ) × ℕ) → ℝ,Measurable H ∧ Integrable H P ∧
      (∀ w,∀ t : NNReal,t≤r →
        |(∑ i∈T,(j i:ℝ)*(rowHitCount (j i) t (w i)-firstRowExposure (j i) q t (w i)))/G-
          (∑ i∈T,(j i:ℝ)*(rowHitCount (j i) t (w i)-firstHitCDF (j i) q t))/G|≤H w) ∧
      (∫ w,H w ∂P)≤ (∑ i∈T,(j i:ℝ)*(2*(q*j i)^2*r^2))/G := by
  intro q P T
  let U i (z : (Fin (j i) → ℝ) × ℕ) := ∫ u in (0:ℝ)..r,|rowHitDrift (j i) q u z|
  have meas i : Measurable (U i) := by
    dsimp only [U];simp_rw [intervalIntegral.integral_of_le r.coe_nonneg]
    exact (row_drift_measurable (j i) q).abs.stronglyMeasurable.integral_prod_left'.measurable
  have non i z : 0≤U i z := intervalIntegral.integral_nonneg r.coe_nonneg fun _ _ => abs_nonneg _
  have rowInt i : Integrable (U i) (clockRowLaw (j i) ν) := by
    have large (z u) (un : 0≤u) : |rowHitDrift (j i) q u z|≤q*j i := by
      obtain ⟨_,hn,hh⟩ := physical_first_hit_hazard_bound (j i) (show 0≤q from measureReal_nonneg) (show q≤1 from measureReal_le_one) un
      have p := (physical_first_hit_cdf_derivative (j i) ν u).1 un
      letI : IsProbabilityMeasure ((clockRowLaw (j i) ν).map (firstOrdinaryHit (j i) u)) := isProbabilityMeasure_map (first_ordinary_hit_measurable _ _).aemeasurable
      have pn : 0≤firstHitCDF (j i) q u := p ▸ measureReal_nonneg
      have pu : firstHitCDF (j i) q u≤1 := p ▸ measureReal_le_one
      have absb : |rowHitCount (j i) u z-firstHitCDF (j i) q u|≤1 := by
        by_cases h : z∈rowHit (j i) u <;> simp only [rowHitCount,Set.indicator_apply,h,if_true,if_false] <;> exact abs_le.mpr ⟨by linarith,by linarith⟩
      unfold rowHitDrift
      rw [max_eq_right un,abs_mul,abs_of_nonneg hn]
      simpa only [mul_one] using (mul_le_mul_of_nonneg_left absb hn).trans (by simpa only [mul_one] using hh : firstHitHazard (j i) q u*1≤q*j i)
    apply (integrable_const (q*j i*|(r:ℝ)-0|)).mono' (meas i).aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro z
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro u hu
    rw [uIoc_of_le r.coe_nonneg] at hu
    exact (abs_of_nonneg (abs_nonneg _)).le.trans (large z u hu.1.le)
  have proj i := coordinate_law (fun i => clockRowLaw (j i) ν) i
  have int i : Integrable (fun w => U i (w i)) P := ((proj i).integrable_comp (meas i).aestronglyMeasurable).mpr (rowInt i)
  have mean i : (∫ w,U i (w i) ∂P)≤2*(q*j i)^2*r^2 := by
    rw [←integral_map (proj i).aemeasurable (meas i).aestronglyMeasurable,(proj i).map_eq]
    exact (first_row_volterra_and_expected_uniform_error (j i) ν r).2
  let H := fun (w : ∀ i,(Fin (j i) → ℝ) × ℕ) => (∑ i∈T,(j i:ℝ)*U i (w i))/G
  refine ⟨H,(Finset.measurable_sum _ fun i _ => measurable_const.mul ((meas i).comp (proj i).measurable)).div_const G,
    (integrable_finset_sum T fun i _ => (int i).const_mul (j i:ℝ)).div_const _,?_,?_⟩
  · intro w t tr
    rw [←sub_div,abs_div,abs_of_pos gp,←Finset.sum_sub_distrib]
    apply div_le_div_of_nonneg_right _ gp.le
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i _
    rw [←mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (((first_row_volterra_and_expected_uniform_error (j i) ν r).1 (w i) t tr).2) (Nat.cast_nonneg _)
  · dsimp only [H]
    rw [integral_div,integral_finset_sum T (fun i _ => (int i).const_mul (j i:ℝ))]
    apply div_le_div_of_nonneg_right _ gp.le
    apply sum_le_sum
    intro i _
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (mean i) (Nat.cast_nonneg _)
end GTAll.Clocks
