import GTAll.PrescribedPopulationSlopeUnits
namespace GTAll.Prescribed
open Filter Topology Real

/-- Divergence of the signed Brownian slope from the physical population
ratio and the linear deficit. Only an upper bound for the normalized
curvature is required here. -/
theorem divergent_population_slope_from_moments (d b K : ℕ → ℝ) {B A : ℝ} (bp : 0<B) (ap : 0<A)
    (positive : ∀ᶠ n in atTop,0<d n ∧ 0<K n ∧ K n/d n^2≤A)
    (first : Tendsto (fun n => d n*b n) atTop (𝓝 B))
    (pop : Tendsto (fun n : ℕ => (n:ℝ)/d n^5) atTop atTop) :
    Tendsto (fun n : ℕ => b n*brownianSeedUnit n (K n)) atTop atTop := by
  have large : Tendsto (fun n : ℕ => ((n:ℝ)/d n^5)/(K n/d n^2)) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ (pop.atTop_div_const ap)
    filter_upwards [positive] with n h
    exact div_le_div_of_nonneg_left (div_nonneg (Nat.cast_nonneg _) (pow_nonneg h.1.le _))
      (div_pos h.2.1 (sq_pos_of_pos h.1)) h.2.2
  have root := (tendsto_rpow_atTop (by norm_num : 0<(3:ℝ)⁻¹)).comp large
  apply (first.pos_mul_atTop bp root).congr'
  filter_upwards [positive,eventually_gt_atTop (0:ℕ)] with n h np
  exact (population_slope_from_moments (by exact_mod_cast np) h.1 h.2.1).symm
end GTAll.Prescribed
