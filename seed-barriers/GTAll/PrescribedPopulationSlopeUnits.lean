import GTAll.PrescribedBrownianUnits
namespace GTAll.Prescribed
open Filter Topology Real

/-- Rewrite the slope with the three dimensionless quantities used to
construct admissible filler populations. Its sign comes from b alone. -/
theorem population_slope_from_moments {n d b K : ℝ} (np : 0<n) (dp : 0<d) (kp : 0<K) :
    b*brownianSeedUnit n K=(d*b)*((n/d^5)/(K/d^2))^((3:ℝ)⁻¹) := by
  have ratio : ((n/K)/d^3)=((n/d^5)/(K/d^2)) := by field_simp; ring
  have cube : (d ^ (3:ℕ)) ^ ((3:ℝ)⁻¹) = d := by
    simpa using Real.pow_rpow_inv_natCast dp.le (by decide : (3:ℕ)≠0)
  rw [←ratio,Real.div_rpow (div_nonneg np.le kp.le) (pow_nonneg dp.le _),cube]
  unfold brownianSeedUnit
  field_simp [dp.ne']; ring

/-- Finite slope limit obtained from the actual linear and curvature
coefficients and the population/degree ratio. -/
theorem finite_population_slope_from_moments (d b K : ℕ → ℝ) {B R A : ℝ} (rp : 0<R) (ap : 0<A)
    (positive : ∀ᶠ n in atTop,0<d n ∧ 0<K n)
    (first : Tendsto (fun n => d n*b n) atTop (𝓝 B))
    (pop : Tendsto (fun n : ℕ => (n:ℝ)/d n^5) atTop (𝓝 R))
    (second : Tendsto (fun n => K n/d n^2) atTop (𝓝 A)) :
    Tendsto (fun n : ℕ => b n*brownianSeedUnit n (K n)) atTop (𝓝 (B*(R/A)^((3:ℝ)⁻¹))) := by
  have root := ((Real.continuousAt_rpow_const (x:=R/A) (q:=(3:ℝ)⁻¹) (Or.inl (div_pos rp ap).ne')).tendsto).comp (pop.div second ap.ne')
  refine (first.mul root).congr' ?_
  filter_upwards [positive,eventually_gt_atTop (0:ℕ)] with n h hn
  exact (population_slope_from_moments (by exact_mod_cast hn) h.1 h.2).symm
end GTAll.Prescribed
