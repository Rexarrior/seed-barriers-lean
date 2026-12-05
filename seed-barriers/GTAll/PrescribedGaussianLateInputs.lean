import GTAll.PrescribedLateInitialTolerances
import GTAll.PrescribedGaussianBridgeScales
import GTAll.PrescribedGaussianCoordinateBudget
import GTAll.ClockContinuity

namespace GTAll.Prescribed
open Real Filter Topology GTAll.ClockMargins GTAll.Clocks

/-- Verification of all cut, rank and budget inequalities needed for the
original late-time concentration estimate. Each bound holds simultaneously
for every budget at that size with bounded exact Gaussian coordinate. -/
theorem gaussian_late_comparison_inputs {d K b α : ℕ → ℝ} {lo : ℝ}
    (lp : 0<lo) (dg : Tendsto d atTop atTop)
    (sparse : Tendsto (fun n : ℕ => (d n)^4/n) atTop (𝓝 0))
    (coef : ∀ᶠ n in atTop,lo*(d n)^2≤K n ∧ K n≤4*(d n)^2)
    (bp : ∀ᶠ n in atTop,0<b n) (bz : Tendsto b atTop (𝓝 0))
    (center : ∀ᶠ n in atTop,(b n)^2/(4*K n)≤α n ∧ α n≤(b n)^2/K n)
    (large : Tendsto (fun n : ℕ => n*(b n)^3/K n) atTop atTop)
    {ε ρ β : ℝ} (_ep : 0<ε) (rp : 0<ρ) (βp : 0<β) (βu : β<1) (X : ℝ) :
    let J (n : ℕ) := (d n)^2+log ((n:ℝ)+2)
    let h n := (K n*J n/n)^((6:ℝ)⁻¹)/K n
    let u n := clockTime (16*(b n/K n))
    let r n := max (h n) (u n)
    ∀ᶠ n : ℕ in atTop,1≤K n ∧ (d n)^2≤n ∧
      0<h n ∧ (d n)^2*h n≤1 ∧ n*(K n)^2*(h n)^3=sqrt (n*J n/K n) ∧
      1≤n*r n ∧ clockTime (ε/d n)≤r n*n ∧ 8*max (b n) 0/K n≤hitProb (r n) ∧
      1≤ρ*n*d n*K n*(r n)^2 ∧ 1≤ρ*n*d n ∧
      ∀ a : Fin (n+1),|((a.val:ℝ)-n*α n)/sqrt (n*(b n/K n))|≤X →
        0<a.val ∧ (a.val:ℝ)≤n*r n := by
  intro J h u r
  obtain ⟨good,_,nh,tol⟩ := physical_bridge_initial_tolerances lp dg sparse coef
  have hor := (gaussian_comparison_horizon lp (by norm_num : (0:ℝ)<4) dg sparse coef bp bz).2 1 zero_lt_one
  have dk := ((tendsto_pow_atTop (by decide : 2≠0)).comp dg).eventually_ge_atTop (1/lo)
  have tiny := bz.const_mul (1+|X|)
  rw [mul_zero] at tiny
  have ns : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [good,nh.eventually_ge_atTop (max 1 (clockTime β)),tol.eventually_ge_atTop (1/ρ),
    dg.eventually_ge_atTop 1,dg.eventually_ge_atTop (ε/β),dk,coef,hor,bp,center,
    ns.eventually_ge_atTop (1/ρ),eventually_gt_atTop (0:ℕ),
    sparse.eventually (gt_mem_nhds zero_lt_one),large.eventually_ge_atTop ((4*(|X|+1))^2),
    tiny.eventually (gt_mem_nhds zero_lt_one)]
    with n hn nhn tn d1 eb kd kc hz bpos ctr nlarge nz pop Λ small
  have dp := zero_lt_one.trans_le d1
  have np : 0<(n:ℝ) := by exact_mod_cast nz
  have kbase : 1≤(d n)^2*lo := (div_le_iff₀ lp).mp kd
  have k1 : 1≤K n := kbase.trans (by simpa only [mul_comm] using kc.1)
  have kp := zero_lt_one.trans_le k1
  have pp : (d n)^2≤n := (pow_le_pow_right₀ d1 (by decide : 2≤4)).trans (by simpa only [one_mul] using ((div_lt_iff₀ np).mp pop).le)
  have hh : h n≤r n := le_max_left _ _
  have uh : u n≤r n := le_max_right _ _
  have nhle := mul_le_mul_of_nonneg_left hh np.le
  have b16 := clock_inverse (mul_nonneg (by norm_num : (0:ℝ)≤16) (div_nonneg bpos.le kp.le)) hz.1 (by norm_num : (1/2:ℝ)<1)
  have mon : Monotone hitProb := fun _ _ xy => sub_le_sub_left (exp_le_exp.mpr (neg_le_neg xy)) 1
  have atU : 16*(b n/K n)≤u n := by
    have lips := parameter_lipschitz (le_refl (0:ℝ)) b16.1
    rw [b16.2.1,show hitProb 0=0 by simp [hitProb],sub_zero,sub_zero] at lips
    exact lips
  have epsCut : ε/d n≤β := (div_le_iff₀ dp).mpr (by linarith only [(div_le_iff₀ βp).mp eb])
  have square := pow_le_pow_left₀ hn.1.le hh 2
  have scaled := mul_le_mul_of_nonneg_left square (show 0≤(n:ℝ)*d n*K n by positivity)
  have tn' : 1≤((n:ℝ)*d n*K n*(h n)^2)*ρ := (div_le_iff₀ rp).mp tn
  have nlarge' := (div_le_iff₀ rp).mp nlarge
  refine ⟨k1,pp,hn.1,hn.2.2,hn.2.1,((le_max_left _ _).trans nhn).trans nhle,?_,?_,?_,?_,?_⟩
  · exact (clock_mono epsCut βu).trans (((le_max_right _ _).trans nhn).trans (nhle.trans_eq (mul_comm _ _)))
  · rw [max_eq_left bpos.le]
    have cut : 8*b n/K n≤16*(b n/K n) := by
      rw [mul_div_assoc]; linarith only [div_nonneg bpos.le kp.le]
    exact cut.trans (b16.2.1.symm.trans_le (mon uh))
  · change (n:ℝ)*d n*K n*(h n)^2≤n*d n*K n*(r n)^2 at scaled
    nlinarith only [tn',mul_le_mul_of_nonneg_right scaled rp.le]
  · nlinarith only [nlarge',mul_le_mul_of_nonneg_left d1 (mul_nonneg rp.le np.le)]
  · intro a coord
    obtain ⟨ap,budget⟩ := gaussian_coordinate_budget np kp bpos Λ ctr.1 ctr.2 coord
    refine ⟨by exact_mod_cast ap,budget.trans ?_⟩
    have price := mul_le_mul_of_nonneg_right small.le (mul_nonneg np.le (div_nonneg bpos.le kp.le))
    calc (1+|X|)*n*(b n)^2/K n = ((1+|X|)*b n)*(n*(b n/K n)) := by ring
         _ ≤ n*(b n/K n) := by simpa only [one_mul] using price
         _ ≤ n*(16*(b n/K n)) := mul_le_mul_of_nonneg_left (by linarith only [div_nonneg bpos.le kp.le]) np.le
         _ ≤ n*r n := mul_le_mul_of_nonneg_left (atU.trans uh) np.le
end GTAll.Prescribed
