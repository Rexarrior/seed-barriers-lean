import GTAll.PrescribedBrownianUnits
namespace GTAll.Prescribed
open Filter Topology Real

/-- For an actual mean degree asymptotic to s n^(1/5), compute both
population ratios and the manuscript sparsity condition from that one
dimensionless limit. -/
theorem fifth_root_population_scale (d : ℕ → ℝ) {s : ℝ} (sp : 0<s)
    (ratio : Tendsto (fun n : ℕ => d n/(n:ℝ)^((5:ℝ)⁻¹)) atTop (𝓝 s)) :
    Tendsto d atTop atTop ∧ Tendsto (fun n : ℕ => (n:ℝ)/d n^5) atTop (𝓝 (1/s^5)) ∧
    Tendsto (fun n : ℕ => d n^4/n) atTop (𝓝 0) ∧ Tendsto (fun n : ℕ => d n/n) atTop (𝓝 0) := by
  let x (n : ℕ) := (n:ℝ)^((5:ℝ)⁻¹)
  have grow : Tendsto x atTop atTop := (tendsto_rpow_atTop (by norm_num : 0<(5:ℝ)⁻¹)).comp tendsto_natCast_atTop_atTop
  have power (n : ℕ) : x n^5=n := rpow_inv_natCast_pow (Nat.cast_nonneg n) (by decide : 5≠0)
  have nz : ∀ᶠ n in atTop,x n≠0 := (grow.eventually_gt_atTop 0).mono fun _ h => h.ne'
  have reld : Tendsto (fun n => d n/x n) atTop (𝓝 s) := ratio
  have dg : Tendsto d atTop atTop :=
    (reld.pos_mul_atTop sp grow).congr' (nz.mono fun _ h => div_mul_cancel₀ _ h)
  refine ⟨dg,?_,?_,?_⟩
  · have inv := (tendsto_const_nhds (x:=(1:ℝ))).div (reld.pow 5) (pow_ne_zero 5 sp.ne')
    apply inv.congr
    intro n
    change 1 / (d n/x n)^5=(n:ℝ)/d n^5
    rw [div_pow,one_div,inv_div,power]
  · have bound := (reld.pow 4).div_atTop grow
    apply bound.congr'
    filter_upwards [nz] with n nonzero
    rw [←power n,div_pow,div_div,←pow_succ]
  · have bound := reld.div_atTop ((tendsto_pow_atTop (by decide : 4≠0)).comp grow)
    apply bound.congr'
    filter_upwards [nz] with n nonzero
    change d n/x n/x n^4=d n/(n:ℝ)
    rw [←power n,div_div,pow_succ' (x n) 4]
end GTAll.Prescribed
