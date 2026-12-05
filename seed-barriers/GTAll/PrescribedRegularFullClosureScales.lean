import GTAll.PrescribedRegularUniformSizeExponent
namespace GTAll.Prescribed
open Real Filter Topology

/-- Constants for the direct original-graph proof of full completion.
The sample cutoff precedes the integer residual size. The allowance r_n
may converge to zero as a fraction of n arbitrarily slowly. -/
theorem regular_residual_uniform_scales (D : ℕ → ℕ) (r : ℕ → ℝ) {ε : ℝ} (ep : 0<ε) (eu : ε<1)
    (dg : Tendsto (fun n => (D n:ℝ)) atTop atTop)
    (sparse : Tendsto (fun n : ℕ => (D n:ℝ)^2/n) atTop (𝓝 0))
    (small : Tendsto (fun n : ℕ => r n/n) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop,1<(n:ℝ) ∧ 0<D n ∧ 320*(D n)^2≤n*D n ∧
      (D n:ℝ)≤sqrt n ∧ 12≤ε*(D n:ℝ) ∧ 1≤⌊(1-ε)*(D n:ℝ)⌋₊ ∧
      96*16≤ε^2*log n ∧ 64≤ε^2*(D n:ℝ)^2 ∧
      ∀ m : ℕ,0<m → (m:ℝ)≤r n → 1≤log ((n:ℝ)/m) ∧ 2*(1+log 2)≤(ε/4)*log ((n:ℝ)/m) := by
  let C := max 1 (2*(1+log 2)/(ε/4))
  have positive : 0<ε/4 := by positivity
  have growing := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have gd := (tendsto_const_mul_atTop_of_pos ep).mpr dg
  have cg := (tendsto_const_mul_atTop_of_pos (sub_pos.mpr eu)).mpr dg
  have e2 := (tendsto_const_mul_atTop_of_pos (sq_pos_of_pos ep)).mpr growing
  have tiny := small.eventually (gt_mem_nhds (exp_pos (-C)))
  filter_upwards [eventually_gt_atTop (102400:ℕ),sparse.eventually (gt_mem_nhds zero_lt_one),
    gd.eventually_ge_atTop 12,cg.eventually_ge_atTop 1,e2.eventually_ge_atTop (96*16),
    tiny,dg.eventually_gt_atTop 0] with n nwide thin high cap wide tiny dpos
  have np : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have n1 : 1<(n:ℝ) := by exact_mod_cast (by omega : 1<n)
  have dn : 0<D n := by exact_mod_cast dpos
  have square := (div_lt_one np).mp thin
  have root : (D n:ℝ)≤sqrt n := (le_sqrt dpos.le np.le).mpr square.le
  have ncut : (320:ℝ)≤sqrt n := (le_sqrt (by norm_num) np.le).mpr (by exact_mod_cast (by omega : 320^2≤n))
  have price : (320:ℝ)*(D n:ℝ)≤n := (mul_le_mul ncut root dpos.le (sqrt_nonneg _)).trans_eq (mul_self_sqrt np.le)
  have sparse' : 320*(D n)^2≤n*D n := by
    have := mul_le_mul_of_nonneg_right price dpos.le
    rw [pow_two]; exact_mod_cast (by linarith only [this] : (320:ℝ)*((D n:ℝ)*D n)≤n*D n)
  have high' : 12≤ε*(D n:ℝ) := high
  have large := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤12) high' 2
  refine ⟨n1,dn,sparse',root,high',?_,wide,by nlinarith only [large],?_⟩
  · exact (Nat.le_floor (by simpa using cap : ((1:ℕ):ℝ)≤(1-ε)*(D n:ℝ)))
  · intro m mp mr
    have mp' : 0<(m:ℝ) := by exact_mod_cast mp
    have cut := (div_le_div_of_nonneg_right mr np.le).trans_lt tiny
    have invert : exp C<(n:ℝ)/m := by
      rw [exp_neg,←one_div] at cut
      apply (lt_div_iff₀ mp').mpr
      have b := (lt_div_iff₀ (exp_pos C)).mp cut
      rw [div_mul_eq_mul_div,div_lt_one np] at b
      simpa only [mul_comm] using b
    have logPrice : C≤log ((n:ℝ)/m) := (lt_log_iff_exp_lt (div_pos np mp')).mpr invert |>.le
    refine ⟨(le_max_left ..).trans logPrice,?_⟩
    have b := (div_le_iff₀ positive).mp (show 2*(1+log 2)/(ε/4)≤log ((n:ℝ)/m) from (le_max_right ..).trans logPrice)
    simpa only [mul_comm] using b
end GTAll.Prescribed
