import GTAll.EnumerationResidualHistoryLog
namespace GTAll.Enumeration
open Finset Filter Topology Real
open scoped Classical

/-- The named prescribed-graph exposure regime implies the finite
post-history hypotheses, and the residual number of ends is asymptotic to nd.
The exposure rank here is exactly the cardinality of selected original pairs. -/
theorem early_exposure_residual_logarithm (D : ℕ → PairingInstance) (d : ℕ → ℝ)
    (grow : Tendsto d atTop atTop) (sparse : Tendsto (fun n : ℕ => (d n)^4/n) atTop (𝓝 0))
    (mean : ∀ᶠ n in atTop,(D n).total=n*d n) (cap : ∀ᶠ n in atTop,((D n).maximum:ℝ)≤2*d n)
    (f : ∀ n,Perfect (Fin (2*(D n).pairs))) (X : ∀ n,Finset (Fin (2*(D n).pairs)))
    (once : ∀ n,Disjoint (X n) ((X n).image (f n).val))
    (early : Tendsto (fun n : ℕ => ((X n).card:ℝ)/(n/d n)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ((D n).total-2*(X n).card)/(n*d n)) atTop (𝓝 1) ∧
    ∀ᶠ n : ℕ in atTop,
      let R := (X n∪(X n).image (f n).val)ᶜ
      ∃ e : Fin (2*((D n).pairs-(X n).card)) ≃ ↥R,
        let T : PairingInstance := ⟨(D n).vertices,(D n).pairs-(X n).card,fun j => (D n).owner (e j).val⟩
        let ν := T.factorialSum 2/T.total
        T.total=n*d n-2*(X n).card ∧ 0<T.simpleMass ∧
        |log T.simpleMass+ν/2+ν^2/4|≤64704*(d n)^3/n := by
  have inv := tendsto_inv_atTop_zero.comp grow
  have price := early.mul (inv.pow 2)
  simp only [zero_pow (by decide : 2≠0),mul_zero] at price
  have ratio : Tendsto (fun n : ℕ => ((X n).card:ℝ)/(n*d n)) atTop (𝓝 0) := by
    apply price.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ),grow.eventually_gt_atTop 0] with n nz dp
    dsimp
    have n0 : (n:ℝ)≠0 := Nat.cast_ne_zero.mpr nz.ne'
    field_simp [n0,dp.ne']
    ring
  constructor
  · have lim := (tendsto_const_nhds (x:=(1:ℝ))).sub (ratio.const_mul 2)
    rw [mul_zero,sub_zero] at lim
    apply lim.congr'
    filter_upwards [mean,eventually_gt_atTop (0:ℕ),grow.eventually_gt_atTop 0] with n row nz dp
    rw [row]
    have n0 : (n:ℝ)≠0 := Nat.cast_ne_zero.mpr nz.ne'
    field_simp [n0,dp.ne']
  · filter_upwards [mean,cap,eventually_gt_atTop (0:ℕ),grow.eventually_ge_atTop 1,
      ratio.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4)),
      sparse.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/20480))] with n row deg nz d1 small thin
    have np : 0<(n:ℝ) := by exact_mod_cast nz
    have dp := zero_lt_one.trans_le d1
    have enough : 20480*d n≤n := by
      have up := (div_lt_iff₀ np).mp thin
      have pow := pow_le_pow_right₀ d1 (by decide : 1≤4)
      rw [pow_one] at pow
      linarith only [up,pow]
    have count := (div_lt_iff₀ (mul_pos np dp)).mp small
    exact residual_history_log_error (D n) dp row enough deg (f n) (X n) (once n) (by linarith only [count])
end GTAll.Enumeration
