import GTAll.PrescribedWindowEndpointTolerance

namespace GTAll.Prescribed
open Filter Topology Real

/-- Both conditional endpoint prices go to zero for any printed near-full
allowance, even when the allowance shrinks more slowly than the one
used in the macroscopic comparison. -/
theorem residual_terminal_prices {d e : ℕ → ℝ} (dg : Tendsto d atTop atTop)
    (sparse : Tendsto (fun n : ℕ => (d n)^4/n) atTop (𝓝 0))
    (precision : Tendsto (fun n : ℕ => (n:ℝ)*(e n)^2/(d n)^2) atTop atTop) :
    Tendsto (fun n : ℕ => exp (96*(d n)^2-n/(d n)^2)+
      2*exp (96*(d n)^2-2*n*(e n)^2)) atTop (𝓝 0) := by
  have big := (tendsto_pow_atTop (by decide : 2≠0)).comp dg
  have cost := (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp big)).const_mul 3
  rw [mul_zero] at cost
  apply squeeze_zero' (.of_forall fun _ => by positivity) _ cost
  filter_upwards [precision.eventually_ge_atTop 97, sparse.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/97)),
    dg.eventually_gt_atTop 0,eventually_gt_atTop (0:ℕ)] with n pr small dp nn
  have np : 0<(n:ℝ) := by exact_mod_cast nn
  have d2 := sq_pos_of_pos dp
  have s1 := (div_lt_iff₀ np).mp small
  have a : 97*(d n)^2≤(n:ℝ)/(d n)^2 := (le_div_iff₀ d2).mpr (by nlinarith only [s1])
  have b := (le_div_iff₀ d2).mp pr
  have first := exp_le_exp.mpr (show 96*(d n)^2-n/(d n)^2≤ -(d n)^2 by linarith only [a])
  have second := exp_le_exp.mpr (show 96*(d n)^2-2*n*(e n)^2≤ -(d n)^2 by linarith only [b,sq_nonneg (d n)])
  change _≤3*exp (-(d n)^2)
  linarith only [first,second]
end GTAll.Prescribed
