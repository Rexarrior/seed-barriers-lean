import GTAll.PrescribedBrownianCutRoom
import GTAll.PrescribedLateInitialTolerances
import GTAll.ClockContinuity
import GTAll.ClockTileTimes
namespace GTAll.Prescribed
open Real Filter Topology GTAll.ClockMargins GTAll.Clocks

/-- All physical late-concentration tests on the true Brownian horizon
h0. The deficit is signed and may vanish at infinitely many indices. -/
theorem brownian_late_comparison_inputs {d K b : ℕ → ℝ} {lo L : ℝ} (lp : 0<lo)
    (dg : Tendsto d atTop atTop) (sparse : Tendsto (fun n : ℕ => (d n)^4/n) atTop (𝓝 0))
    (coef : ∀ᶠ n in atTop,lo*(d n)^2≤K n ∧ K n≤4*(d n)^2)
    (lam : ∀ᶠ n : ℕ in atTop,|b n*brownianSeedUnit n (K n)|≤L)
    {ρ β : ℝ} (ε : ℝ) (rp : 0<ρ) (βp : 0<β) (βu : β<1) (X : ℝ) :
    let J (n : ℕ) := (d n)^2+log ((n:ℝ)+2)
    let h n := (K n*J n/n)^((6:ℝ)⁻¹)/K n
    ∀ᶠ n : ℕ in atTop,1≤K n ∧ (d n)^2≤n ∧
      0<h n ∧ (d n)^2*h n≤1 ∧ n*(K n)^2*(h n)^3=sqrt (n*J n/K n) ∧
      1≤n*h n ∧ clockTime (ε/d n)≤h n*n ∧ 8*max (b n) 0/K n≤hitProb (h n) ∧
      1≤ρ*n*d n*K n*(h n)^2 ∧ 1≤ρ*n*d n ∧ X*brownianSeedUnit n (K n)≤n*h n := by
  intro J h
  let Q := max 1 (16*L)
  have Qp : 0<Q := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨good,ψ,nh,tol⟩ := physical_bridge_initial_tolerances lp dg sparse coef
  have dk := ((tendsto_pow_atTop (by decide : 2≠0)).comp dg).eventually_ge_atTop (1/lo)
  have ns : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [good,ψ.eventually_ge_atTop (Q^3),nh.eventually_ge_atTop (max 1 (clockTime β)),
    tol.eventually_ge_atTop (1/ρ),dg.eventually_ge_atTop 1,dg.eventually_ge_atTop (ε/β),dk,coef,lam,
    ns.eventually_ge_atTop (1/ρ),eventually_gt_atTop (0:ℕ),sparse.eventually (gt_mem_nhds zero_lt_one),
    (brownian_scales lp dg sparse coef).1.eventually_ge_atTop X] with n hn huge nhn tn d1 eb kd kc signedCut nlarge nz pop seed
  have dp := zero_lt_one.trans_le d1
  have np : 0<(n:ℝ) := by exact_mod_cast nz
  have kbase : 1≤(d n)^2*lo := (div_le_iff₀ lp).mp kd
  have k1 : 1≤K n := kbase.trans (by simpa only [mul_comm] using kc.1)
  have kp := zero_lt_one.trans_le k1
  have pp : (d n)^2≤n := (pow_le_pow_right₀ d1 (by decide : 2≤4)).trans (by simpa only [one_mul] using ((div_lt_iff₀ np).mp pop).le)
  let u := brownianClockUnit n (K n)
  let a := brownianSeedUnit n (K n)
  obtain ⟨ap,up,ku,nu,_⟩ := brownian_units np kp
  have lg : 0≤log ((n:ℝ)+2) := log_nonneg (by linarith only [np] : 1≤(n:ℝ)+2)
  have jpos : 0<J n := add_pos_of_pos_of_nonneg (sq_pos_of_pos dp) lg
  have ident := (physical_bridge_clock_identities np kp jpos).1
  change (h n/u)^3=n*(K n)^2*(h n)^3 at ident
  have cube : Q^3≤(h n/u)^3 := huge.trans_eq (hn.2.1.symm.trans ident.symm)
  have ratio : Q≤h n/u := by
    by_contra! low
    exact (not_lt_of_ge cube) (pow_lt_pow_left₀ low (div_nonneg hn.1.le up.le) (by decide : 3≠0))
  have grow := mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=2) d1) hn.1.le
  have hh : h n≤1 := (show h n≤(d n)^2*h n by simpa only [one_mul] using grow).trans hn.2.2
  have bridge := brownian_cut_margin_and_budget np kp ap up ku nu signedCut ((le_div_iff₀ up).mp ratio) hh seed
  have epsCut : ε/d n≤β := (div_le_iff₀ dp).mpr (by linarith only [(div_le_iff₀ βp).mp eb])
  have tn' : 1≤((n:ℝ)*d n*K n*(h n)^2)*ρ := (div_le_iff₀ rp).mp tn
  have nlarge' := (div_le_iff₀ rp).mp nlarge
  refine ⟨k1,pp,hn.1,hn.2.2,hn.2.1,(le_max_left _ _).trans nhn,?_,bridge.1,?_,?_,bridge.2⟩
  · exact (clock_mono epsCut βu).trans (((le_max_right _ _).trans nhn).trans_eq (mul_comm _ _))
  · linarith only [tn']
  · nlinarith only [nlarge',mul_le_mul_of_nonneg_left d1 (mul_nonneg rp.le np.le)]
end GTAll.Prescribed
