import GTAll.ReferenceOriginalSeparationPrice
namespace GTAll.Quenched
open Real

/-- The physical curvature outside the clipped rank strip dominates a
diverging number of noise units throughout the printed d⁷≤n band. -/
theorem physical_curvature_separation_scale {n d q qmin lo a m B ℓ : ℝ}
    (np : 0<n) (dp : 0<d) (qp : 0<qmin) (qc : qmin≤q) (lp : 0<lo)
    (bp : 0<B) (logp : 0<ℓ) (high : d^7≤n)
    (count : qmin*d^2/(2*n)≤a) (derivative : lo*d≤m) :
    let Δ := (B*n/d^4)/ℓ^2
    let w := sqrt (n/(q*d^3))
    let level := qmin*sqrt qmin*lo^2*B^2*d/(16*ℓ^4)
    0<level ∧ 2*(level*w)≤a*m^2/4*Δ^2 := by
  intro Δ w level
  have qpos := qp.trans_le qc
  have root := sqrt_pos.mpr qp
  have wp : 0<w := sqrt_pos.mpr (div_pos np (mul_pos qpos (pow_pos dp 3)))
  have ws : w^2=n/(q*d^3) := sq_sqrt (by positivity)
  have lower : (sqrt qmin*w*d^5)^2≤n^2 := by
    rw [mul_pow,mul_pow,ws,sq_sqrt qp.le]
    have eq : qmin*(n/(q*d^3))*(d^5)^2=(qmin/q)*(n*d^7) := by field_simp; ring
    rw [eq]
    calc _ ≤ 1*(n*d^7) := mul_le_mul_of_nonneg_right ((div_le_one qpos).mpr qc) (by positivity)
         _ ≤ n^2 := by rw [one_mul,pow_two]; exact mul_le_mul_of_nonneg_left high np.le
  have size : sqrt qmin*w*d^5≤n := (sq_le_sq₀ (by positivity) np.le).mp lower
  have main := mul_le_mul count (pow_le_pow_left₀ (mul_nonneg lp.le dp.le) derivative 2)
    (sq_nonneg _) (le_trans (by positivity) count)
  have term := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right main (by norm_num : (0:ℝ)≤4)) (sq_nonneg Δ)
  refine ⟨by dsimp only [level]; positivity,le_trans ?_ term⟩
  have paid := mul_le_mul_of_nonneg_left size (by positivity : 0≤qmin*lo^2*B^2/(8*d^4*ℓ^4))
  dsimp only [Δ,level]
  convert paid using 1 <;> field_simp <;> ring
end GTAll.Quenched
