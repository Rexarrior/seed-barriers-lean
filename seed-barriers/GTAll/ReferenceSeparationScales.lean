import GTAll.DeadlineUniformGrowth

namespace GTAll.Quenched
open Real Filter Topology

/-- Uniform separation of the outside of the printed logarithmic strip
from noise of order w. Taking k=4 gives the curvature window and k=5 gives the seed
mask tolerance; q is quantified after the sample-size cutoff. -/
theorem physical_log_width_negligible (k : ℕ) {d : ℕ → ℝ} {B qmin : ℝ} (bp : 0<B) (qp : 0<qmin)
    (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0)) :
    ∀ ε>0,∀ᶠ n : ℕ in atTop,∀ q : ℝ,qmin≤q →
      sqrt ((n:ℝ)/(q*(d n)^3))*(log n)^k/(B*n/(d n)^4)<ε := by
  intro ε ep
  have rate := (deadline_mask_small_terms (k*2) pos lower upper).2 5 (by decide)
  have v := rate.div_const (B^2*qmin)
  rw [zero_div] at v
  filter_upwards [pos,eventually_gt_atTop (0:ℕ),v.eventually (gt_mem_nhds (sq_pos_of_pos ep))] with n dp nz tiny
  intro q bound
  have np : 0<(n:ℝ) := by exact_mod_cast nz
  have qpos := qp.trans_le bound
  let w := sqrt ((n:ℝ)/(q*(d n)^3))
  let x := w*(log n)^k/(B*n/(d n)^4)
  have ws : w^2=(n:ℝ)/(q*(d n)^3) := sq_sqrt (by positivity)
  have id : x^2=((d n)^5*(log n)^(k*2)/n)/(B^2*q) := by
    dsimp only [x]; rw [div_pow,mul_pow,ws,←pow_mul]; field_simp; ring
  have lim : x^2<ε^2 := by
    rw [id]
    exact (div_le_div_of_nonneg_left (by positivity) (mul_pos (sq_pos_of_pos bp) qp)
      (mul_le_mul_of_nonneg_left bound (sq_nonneg B))).trans_lt tiny
  exact (sq_lt_sq₀ (by positivity) ep.le).mp lim

/-- The cost of evaluating the real minimum at an integer rank,
after normalization, vanishes uniformly on the coefficient band. -/
theorem physical_rounding_vanishes {d : ℕ → ℝ} (U : ℝ)
    (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0)) :
    ∀ ε>0,∀ᶠ n : ℕ in atTop,∀ M s w : ℝ,0≤s → s≤U*d n → M≤(d n)^2/n → 1≤w →
      M*s^2/(2*w)<ε := by
  intro ε ep
  have lim := ((deadline_mask_small_terms 0 pos lower upper).2 4 (by decide)).const_mul (U^2/2)
  simp only [pow_zero,mul_one,mul_zero] at lim
  filter_upwards [pos,eventually_gt_atTop (0:ℕ),lim.eventually (gt_mem_nhds ep)] with n dp nz small
  intro M s w sn hi cap wide
  have np : 0<(n:ℝ) := by exact_mod_cast nz
  have ub := mul_le_mul cap (pow_le_pow_left₀ sn hi 2) (sq_nonneg _) (by positivity)
  have den : (0:ℝ)<2*w := by linarith only [wide]
  have qty : 0≤(d n)^2/n*(U*d n)^2 := by positivity
  apply lt_of_le_of_lt _ small
  calc _ ≤ ((d n)^2/n*(U*d n)^2)/(2*w) := div_le_div_of_nonneg_right ub den.le
       _ ≤ ((d n)^2/n*(U*d n)^2)/2 := div_le_div_of_nonneg_left qty (by norm_num) (by linarith only [wide])
       _ = _ := by ring
end GTAll.Quenched
