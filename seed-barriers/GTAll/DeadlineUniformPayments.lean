import GTAll.DeadlineUniformGrowth
import GTAll.DeadlineSampleScales

namespace GTAll.Quenched
open Filter Topology Real

/-- The three finite smallness tests used for the Bernoulli replacement,
higher thresholds, and integer rank rounding hold at one common index
before any environment is sampled. All constants may be fixed independently. -/
theorem deadline_uniform_small_payments {d : ℕ → ℝ} {B C K a c h e : ℝ}
    (Bp : 0<B) (ap : 0<a) (cp : 0<c) (hp : 0<h) (_ep : 0≤e)
    (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, let ℓ := log n
      let H := B*n/(d n)^4
      let A := H/ℓ^5
      C^3*n/(3*(d n)^6)+C/(2*d n)+K*C^2*n/(2*(d n)^8)≤A ∧
      C^3*n/(d n)^6≤a*A/2 ∧ h*d n+e*(d n)*A≤(c*n/(d n)^3)/ℓ^2 := by
  have small := (deadline_replacement_limits (C^3/3) (C/2) (K*C^2/2) pos lower upper).1
  have high := (deadline_replacement_limits (C^3) 0 0 pos lower upper).1
  have cap := (deadline_replacement_limits (e*B/h) 0 0 pos lower upper).2
  have ns : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [pos,ns.eventually_gt_atTop 1,small.eventually (gt_mem_nhds Bp),
    high.eventually (gt_mem_nhds (show 0<a*B/2 by positivity)),cap.eventually (gt_mem_nhds (div_pos cp hp))] with n dp nn x y z
  have np := zero_lt_one.trans nn
  have lp := log_pos nn
  let unit := (n:ℝ)/((d n)^4*(log n)^5)
  let ref := (n:ℝ)/((d n)^3*(log n)^2)
  have u₀ : 0<unit := by dsimp [unit]; positivity
  have r₀ : 0<ref := by dsimp [ref]; positivity
  have price := (div_lt_iff₀ u₀).mp x
  have higher := (div_lt_iff₀ u₀).mp y
  have rounding := (div_lt_iff₀ r₀).mp z
  dsimp only
  constructor
  · convert price.le using 1 <;> dsimp only [unit] <;> ring
  constructor
  · convert higher.le using 1 <;> dsimp only [unit] <;> ring
  · have v := mul_le_mul_of_nonneg_left rounding.le hp.le
    convert v using 1 <;> dsimp only [unit,ref] <;> field_simp <;> ring

end GTAll.Quenched
