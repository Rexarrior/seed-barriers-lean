import GTAll.QuenchedFourierCutoff
namespace GTAll.Quenched
open Real Filter Topology
/-- At the manuscript cutoff the averaged revealment variance bound
vanishes. The two physical cap failure terms may come from independent
uniform estimates and need not use identical constants. -/
theorem original_fourier_bound_vanishes {d η ζ : ℕ → ℝ} (C E : ℝ) (cn : 0≤C) (en : 0≤E)
    (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0))
    (fail : Tendsto η atTop (𝓝 0)) (weighted : Tendsto (fun n : ℕ => (n:ℝ)^2*ζ n) atTop (𝓝 0))
    (ep : ∀ᶠ n in atTop,0≤η n ∧ 0≤ζ n) :
    let j n := ⌊(d n)^((4:ℝ)⁻¹)⌋₊
    Tendsto (fun n : ℕ => (j n:ℝ)*(j n+1:ℝ)*(C*(log n/d n))+8*η n+
      (E*(log n)^2+2*(n:ℝ)^2*ζ n)/(j n+1:ℝ)) atTop (𝓝 0) := by
  intro j
  let y n := (d n)^((4:ℝ)⁻¹)
  have rates := original_fourier_cutoff_rates pos lower upper
  have costs := (((rates.1.const_mul (2*C)).add (fail.const_mul 8)).add (rates.2.const_mul E)).add
    (weighted.const_mul 2)
  simp only [mul_zero,add_zero] at costs
  apply squeeze_zero' _ _ costs
  · filter_upwards [ep,pos,eventually_ge_atTop 1] with n ok dp hn
    have lg := log_nonneg (show (1:ℝ)≤n by exact_mod_cast hn)
    have hz := ok.2
    have he := ok.1
    positivity
  · filter_upwards [(component_window_rates pos lower upper).1.eventually_ge_atTop 1,
      eventually_ge_atTop 1,ep] with n large hn ok
    have yp : 1≤y n := Real.one_le_rpow large (by norm_num)
    have lg := log_nonneg (show (1:ℝ)≤n by exact_mod_cast hn)
    have id : (y n)^4=d n := Real.rpow_inv_natCast_pow (zero_le_one.trans large) (by decide : 4≠0)
    have pr := rounded_fourier_prices (y:=y n) (δ:=C*(log n/d n)) (energy:=E*(log n)^2) yp lg cn en
      (mul_nonneg cn (div_nonneg lg (zero_le_one.trans large))) (by rw [id]; exact le_of_eq (mul_div_assoc ..).symm) le_rfl
    have one : 1≤(j n:ℝ)+1 := by linarith only [Nat.cast_nonneg (α:=ℝ) (j n)]
    have cap := div_le_self (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) (sq_nonneg (n:ℝ))) ok.2) one
    change 2*(n:ℝ)^2*ζ n/((j n:ℝ)+1)≤2*(n:ℝ)^2*ζ n at cap
    have read := pr.2.1
    have high := pr.2.2
    change (j n:ℝ)*(j n+1:ℝ)*(C*(log n/d n))≤2*C*log n/(y n)^2 at read
    change E*(log n)^2/(j n+1:ℝ)≤E*(log n)^2/y n at high
    change _≤2*C*(log n/(y n)^2)+8*η n+E*((log n)^2/y n)+2*((n:ℝ)^2*ζ n)
    rw [add_div]
    exact (add_le_add (add_le_add_right read (8*η n)) (add_le_add high cap)).trans_eq (by ring)
end GTAll.Quenched
