import GTAll.PrescribedWindowGaussianScales

namespace GTAll.Prescribed
open Real Filter Topology

noncomputable def brownianSeedUnit (n K : ℝ) := (n/K)^((3:ℝ)⁻¹)
noncomputable def brownianClockUnit (n K : ℝ) := (n*K^2)^(-((3:ℝ)⁻¹))

/-- All five exact scale identities at the start of the compact-clock
argument, with precisely the paper's real powers. -/
theorem brownian_units {n K : ℝ} (np : 0<n) (kp : 0<K) :
    let a := brownianSeedUnit n K
    let u := brownianClockUnit n K
    0<a ∧ 0<u ∧ K*u=1/a ∧ n*u=a^2 ∧ n*K*u^2=a ∧ a*u=1/K ∧ n*K^2*u^3=1 := by
  intro a u
  have ap : 0<a := rpow_pos_of_pos (div_pos np kp) _
  have up : 0<u := rpow_pos_of_pos (mul_pos np (sq_pos_of_pos kp)) _
  have ac : a^3=n/K := rpow_inv_natCast_pow (div_pos np kp).le (by decide : 3≠0)
  have uc : u^3=(n*K^2)⁻¹ := by
    dsimp [u,brownianClockUnit]
    rw [rpow_neg (mul_nonneg np.le (sq_nonneg K)),inv_pow]
    exact congrArg Inv.inv (show ((n*K^2)^((3:ℝ)⁻¹))^3=n*K^2 from rpow_inv_natCast_pow (mul_nonneg np.le (sq_nonneg K)) (by decide : 3≠0))
  have prod : (a*K)*u=1 := by
    apply (pow_left_inj₀ (mul_nonneg (mul_nonneg ap.le kp.le) up.le) zero_le_one (by decide : 3≠0)).mp
    rw [mul_pow,mul_pow,ac,uc,one_pow]
    field_simp [np.ne',kp.ne']; ring
  have ueq : u=1/(a*K) := (eq_div_iff (mul_pos ap kp).ne').mpr (by linarith only [prod])
  have neq : n=a^3*K := ((eq_div_iff kp.ne').mp ac).symm
  rw [ueq,neq]
  refine ⟨ap,one_div_pos.mpr (mul_pos ap kp),?_,?_,?_,?_,?_⟩ <;> field_simp [ap.ne',kp.ne'] <;> ring

/-- The compact clock and the real seed unit with K comparable to d².
Smallest and largest admissible seed coordinates are treated at the original
scales; the auxiliary bounds follow from d⁴/n→0. -/
theorem brownian_scales {d K : ℕ → ℝ} {k : ℝ} (kp : 0<k)
    (dg : Tendsto d atTop atTop) (small : Tendsto (fun n : ℕ => d n^4/n) atTop (𝓝 0))
    (coef : ∀ᶠ n in atTop,k*(d n)^2≤K n ∧ K n≤4*(d n)^2) :
    let a (n : ℕ) := brownianSeedUnit n (K n)
    let u (n : ℕ) := brownianClockUnit n (K n)
    Tendsto a atTop atTop ∧ Tendsto (fun n : ℕ => a n/n) atTop (𝓝 0) ∧
    Tendsto u atTop (𝓝 0) ∧ Tendsto (fun n => d n*u n) atTop (𝓝 0) := by
  intro a u
  have env : ∀ᶠ n : ℕ in atTop,0<(n:ℝ) ∧ 1≤d n ∧ 0<K n ∧ k*d n≤K n ∧ K n≤4*d n^4 := by
    filter_upwards [coef,dg.eventually_ge_atTop 1,eventually_gt_atTop (0:ℕ)] with n h d1 np
    have dp := zero_lt_one.trans_le d1
    have ds : d n≤d n^2 := by nlinarith only [mul_nonneg dp.le (sub_nonneg.mpr d1)]
    have ds2 : d n^2≤d n^4 := by simpa only [←pow_mul] using pow_le_pow_left₀ dp.le ds 2
    exact ⟨by exact_mod_cast np,d1,(mul_pos kp (sq_pos_of_pos dp)).trans_le h.1,
      (mul_le_mul_of_nonneg_left ds kp.le).trans h.1,h.2.trans (by linarith only [ds2])⟩
  have grow : Tendsto (fun n : ℕ => n/K n) atTop atTop := by
    apply tendsto_atTop.mpr
    intro y
    let Y := max 1 y
    have yp : 0<Y := zero_lt_one.trans_le (le_max_left _ _)
    filter_upwards [env,small.eventually (gt_mem_nhds (show 0<1/(4*Y) by positivity))] with n z h
    apply (le_max_right 1 y).trans
    apply (le_div_iff₀ z.2.2.1).mpr
    have h' := (div_lt_div_iff₀ z.1 (by positivity : 0<4*Y)).mp h
    linarith only [mul_le_mul_of_nonneg_left z.2.2.2.2 yp.le,h']
  have ag : Tendsto a atTop atTop := (tendsto_rpow_atTop (by norm_num : 0<(3:ℝ)⁻¹)).comp grow
  have inv := (tendsto_inv_atTop_zero (𝕜:=ℝ)).comp ag
  have zero := inv.const_mul (1/k)
  rw [mul_zero] at zero
  have all : ∀ᶠ n : ℕ in atTop,0≤a n/n ∧ 0≤u n ∧ 0≤d n*u n ∧
      a n/n≤(1/k)*(a n)⁻¹ ∧ u n≤(1/k)*(a n)⁻¹ ∧ d n*u n≤(1/k)*(a n)⁻¹ := by
    filter_upwards [env,ag.eventually_ge_atTop 1] with n z a1
    obtain ⟨np,d1,Kp,kd,_⟩ := z
    obtain ⟨ap,up,ku,nu,_,_,_⟩ := brownian_units np Kp
    change K n*u n=1/a n at ku
    change n*u n=a n^2 at nu
    have du : d n*u n≤(1/k)*(a n)⁻¹ := by
      have h := mul_le_mul_of_nonneg_right kd up.le
      rw [ku] at h
      apply (le_of_mul_le_mul_left _ kp)
      linarith only [h,show k*((1/k)*(a n)⁻¹)=1/a n by field_simp]
    have un : u n≤d n*u n := le_mul_of_one_le_left up.le d1
    have au : a n/n≤u n := (div_le_iff₀ np).mpr (by
      change a n≤u n*n
      rw [mul_comm,nu]
      nlinarith only [mul_nonneg ap.le (sub_nonneg.mpr a1)])
    exact ⟨div_nonneg ap.le np.le,up.le,mul_nonneg (zero_le_one.trans d1) up.le,au.trans (un.trans du),un.trans du,du⟩
  exact ⟨ag,squeeze_zero' (all.mono fun _ h => h.1) (all.mono fun _ h => h.2.2.2.1) zero,
    squeeze_zero' (all.mono fun _ h => h.2.1) (all.mono fun _ h => h.2.2.2.2.1) zero,
    squeeze_zero' (all.mono fun _ h => h.2.2.1) (all.mono fun _ h => h.2.2.2.2.2) zero⟩

end GTAll.Prescribed
