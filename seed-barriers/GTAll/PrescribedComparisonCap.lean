import GTAll.HistoryCeiling
import GTAll.ClockTileTimes

namespace GTAll.Prescribed
open Filter Topology Real GTAll.Clocks GTAll.Enumeration GTAll.ClockMargins

/-- Exact cap used to compare simple and unconditioned physical histories.
The ceiling costs at most d/n in the history error. -/
theorem comparison_cap_limits (k : ℕ → ℕ) {d h : ℕ → ℝ}
    (mass : ∀ᶠ n in atTop,(endCount (k n):ℝ)=n*d n)
    (dg : Tendsto d atTop atTop) (smallDegree : Tendsto (fun n : ℕ => d n/n) atTop (𝓝 0))
    (many : Tendsto (fun n : ℕ => n*d n*h n) atTop atTop)
    (hn : ∀ᶠ n in atTop,0≤h n) (early : Tendsto (fun n => (d n)^2*h n) atTop (𝓝 0)) :
    let m n := ⌈4*(endCount (k n):ℝ)*h n⌉₊
    let c := 2*(exp (-(1/2:ℝ))-1/2)^2
    (∀ᶠ n : ℕ in atTop,1≤d n ∧ 0<n ∧ 0<m n ∧ 4*m n≤endCount (k n) ∧ 4*(endCount (k n):ℝ)*h n≤(m n:ℝ)) ∧
    Tendsto m atTop atTop ∧ Tendsto (fun n : ℕ => (m n:ℝ)*d n/n) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => 24*(m n:ℝ)*d n/n+exp (-c*m n)) atTop (𝓝 0) := by
  intro m c
  have mg : Tendsto (fun n => (m n:ℝ)) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ many
    filter_upwards [mass,hn,dg.eventually_ge_atTop 0] with n eq h0 d0
    have x := Nat.le_ceil (4*(endCount (k n):ℝ)*h n)
    change 4*(endCount (k n):ℝ)*h n≤(m n:ℝ) at x
    rw [eq] at x
    have non : 0≤(n:ℝ)*d n*h n := mul_nonneg (mul_nonneg (Nat.cast_nonneg n) d0) h0
    linarith only [x,non]
  have grows : Tendsto m atTop atTop := (tendsto_natCast_atTop_iff (R:=ℝ)).mp mg
  have mz : Tendsto (fun n : ℕ => (m n:ℝ)*d n/n) atTop (𝓝 0) := by
    have lim := (early.const_mul 4).add smallDegree
    simp only [mul_zero,zero_add] at lim
    apply squeeze_zero' ((dg.eventually_ge_atTop 0).mono fun n dn =>
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) dn) (Nat.cast_nonneg _)) _ lim
    filter_upwards [mass,hn,dg.eventually_ge_atTop 0,eventually_gt_atTop (0:ℕ)] with n eq h0 d0 nz
    have np : 0<(n:ℝ) := by exact_mod_cast nz
    have cost : (m n:ℝ)≤4*((n:ℝ)*d n)*h n+1 := by
      dsimp only [m]; rw [eq]
      exact (Nat.ceil_lt_add_one (by positivity)).le
    calc (m n:ℝ)*d n/n ≤ (4*((n:ℝ)*d n)*h n+1)*d n/n :=
           div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right cost d0) np.le
         _ = 4*((d n)^2*h n)+d n/n := by field_simp; ring
  have cp : 0<c := (waiting_supply 1 (by decide)).1
  have price := tendsto_exp_atBot.comp (mg.const_mul_atTop_of_neg (neg_lt_zero.mpr cp))
  have limit := (mz.const_mul 24).add price
  simp only [mul_zero,zero_add] at limit
  refine ⟨ceiling_regime k d h m mass (.of_forall (fun _ => rfl)) dg grows mz,grows,mz,?_⟩
  exact limit.congr' (.of_forall (fun n => by dsimp only [Function.comp_apply]; ring))

/-- The Gaussian lower time u_G already forces a diverging expected
number of served partners whenever the printed Λ diverges. -/
theorem gaussian_comparison_many_pairs {b K d h : ℕ → ℝ}
    (dg : Tendsto d atTop atTop) (small : Tendsto b atTop (𝓝 0))
    (strong : Tendsto (fun n : ℕ => n*(b n)^3/K n) atTop atTop)
    (params : ∀ᶠ n in atTop,0<b n ∧ 0<K n ∧ 16*(b n/K n)≤1/2 ∧ clockTime (16*(b n/K n))≤h n) :
    Tendsto (fun n : ℕ => n*d n*h n) atTop atTop := by
  apply tendsto_atTop_mono' atTop _ strong
  filter_upwards [params,dg.eventually_ge_atTop 1,small.eventually (gt_mem_nhds zero_lt_one)] with n par d1 smallB
  obtain ⟨bp,kp,half,hlo⟩ := par
  have slow := log_le_sub_one_of_pos (by linarith only [half] : 0<1-16*(b n/K n))
  have lag : 16*(b n/K n)≤clockTime (16*(b n/K n)) := by unfold clockTime; linarith only [slow]
  have bw := div_pos bp kp
  have compare : (b n)^3≤b n := by
    calc (b n)^3≤(b n)^1 := pow_le_pow_of_le_one bp.le smallB.le (by decide)
         _ = _ := pow_one _
  have hbig : b n/K n≤h n := (by linarith only [lag,bw] : b n/K n≤clockTime (16*(b n/K n))).trans hlo
  have dh := le_mul_of_one_le_left (bw.le.trans hbig) d1
  calc (n:ℝ)*(b n)^3/K n = n*((b n)^3/K n) := by ring
       _ ≤ n*(d n*h n) := mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right compare kp.le).trans (hbig.trans dh)) (Nat.cast_nonneg _)
       _ = _ := by ring
end GTAll.Prescribed
