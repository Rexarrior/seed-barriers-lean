import GTAll.PrescribedCategoricalFactor
import GTAll.ReferenceCharacteristicLimit

namespace GTAll.ERCenter
open Finset Complex Filter Topology

/-- Gaussian characteristic limit for independent heterogeneous finite
rows. Only large-n rows must satisfy the centering, positivity, and
jump bounds. Each row can encode the whole vector of first-hit marks. -/
theorem categorical_array_product_limit (I : ℕ → Type*) [∀ n,Fintype (I n)]
    (J : ∀ n,I n → Type*) [∀ n i,Fintype (J n i)] (p x : ∀ n,∀ i,J n i → ℝ)
    (m : ℕ → ℝ) (v : ℝ) (tiny : Tendsto m atTop (𝓝 0))
    (rows : ∀ᶠ n in atTop,0≤m n ∧ ∀ i,(∀ j,0≤p n i j) ∧ (∑ j,p n i j)=1 ∧
      (∑ j,p n i j*x n i j)=0 ∧ ∀ j,|x n i j|≤m n)
    (variance : Tendsto (fun n => ∑ i,∑ j,p n i j*(x n i j)^2) atTop (𝓝 v)) :
    Tendsto (fun n => ∏ i,∑ j,(p n i j:ℂ)*Complex.exp ((x n i j:ℂ)*Complex.I))
      atTop (𝓝 (Complex.exp (-(v:ℂ)/2))) := by
  let V n i := ∑ j,p n i j*(x n i j)^2
  let Y n i : ℂ := ∑ j,(p n i j:ℂ)*Complex.exp ((x n i j:ℂ)*Complex.I)
  let G n i := Complex.exp (-(V n i:ℂ)/2)
  let VN n := ∑ i,V n i
  have vg : Tendsto (fun n => Complex.exp (-(VN n:ℂ)/2)) atTop (𝓝 (Complex.exp (-(v:ℂ)/2))) :=
    Complex.continuous_exp.continuousAt.tendsto.comp (((Complex.continuous_ofReal.continuousAt.tendsto.comp variance).neg).div_const _)
  have err : ∀ᶠ n in atTop,‖(∏ i,Y n i)-Complex.exp (-(VN n:ℂ)/2)‖≤2*m n*VN n := by
    filter_upwards [rows,tiny.eventually (gt_mem_nhds zero_lt_one)] with n row small
    have vn i : 0≤V n i := sum_nonneg fun j _ => mul_nonneg ((row.2 i).1 j) (sq_nonneg _)
    have normY i : ‖Y n i‖≤1 := by
      apply (norm_sum_le ..).trans
      rw [←(row.2 i).2.1]
      apply sum_le_sum
      intro j _
      rw [norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ((row.2 i).1 j)]
    have normG i : ‖G n i‖≤1 := by
      have id : G n i=(Real.exp (-(V n i)/2):ℂ) := by simp [G,Complex.ofReal_exp]
      rw [id,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by linarith only [vn i])
    have product : (∏ i,G n i)=Complex.exp (-(VN n:ℂ)/2) := by
      dsimp only [G,VN]; rw [←Complex.exp_sum,←sum_div,sum_neg_distrib,Complex.ofReal_sum]
    rw [←product,show 2*m n*VN n=∑ i,(2*m n)*V n i by dsimp only [VN]; rw [mul_sum]]
    apply (complex_product_error univ _ _ (fun i _ => normY i) (fun i _ => normG i)).trans
    exact sum_le_sum (fun i _ => categorical_gaussian_factor (p n i) (x n i)
      row.1 small.le (row.2 i).1 (row.2 i).2.1 (row.2 i).2.2.1 (row.2 i).2.2.2)
  have lim : Tendsto (fun n => 2*m n*VN n) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using ((tiny.const_mul 2).mul variance)
  have diff := tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (.of_forall (fun _ => norm_nonneg _)) err lim)
  simpa only [sub_add_cancel,zero_add] using diff.add vg
end GTAll.ERCenter
