import GTAll.PrescribedWindowResidualSupremum
import GTAll.ClockTileTimes
import GTAll.PrescribedWindowMaximizer

namespace GTAll.Clocks
open Finset MeasureTheory Filter Topology GTAll.Path GTAll.ClockMargins

noncomputable def physicalResidualMaximumMoment {n : ℕ} (j : Fin n → ℕ) (S : Finset (Fin n))
    (ν : Measure ℕ) (u : ℝ) :=
  let P := Measure.pi (fun i => clockRowLaw (j i) ν)
  let X (i : Fin n) (ω : ∀ v,(Fin (j v) → ℝ) × ℕ) (t : Time 0 u) := if i∈S then 0 else
    residualLoss (j i) t.val (ω i)-residualLoss (j i) 0 (ω i)
  ∫ ω,(⨆ t,|centered X P ω t|)^2 ∂P

/-- Full-window residual increment supremum, in the printed Gaussian units.
This bound already averages the original thresholds and stub clocks. -/
theorem gaussian_residual_price {n : ℕ} (j : Fin n → ℕ) (S : Finset (Fin n))
    (ν : Measure ℕ) [IsProbabilityMeasure ν] {d t : ℝ} (np : 0<n) (dp : 0<d)
    (cap : ∀ i,(j i:ℝ)≤2*d) (tp : 0<t) (small : 16*t≤1/2) :
    0≤physicalResidualMaximumMoment j S ν (clockTime (16*t))/(n*d^2*t) ∧
    physicalResidualMaximumMoment j S ν (clockTime (16*t))/(n*d^2*t)≤
      32768*(d⁻¹+32*d^2*t) := by
  let u := clockTime (16*t)
  have h := clock_inverse (mul_nonneg (by norm_num : 0≤(16:ℝ)) tp.le) small (by norm_num : (1/2:ℝ)<1)
  have un : 0≤u := h.1
  have upper : u≤32*t := h.2.2.trans_eq (by ring)
  have dn : 0<(n:ℝ)*d^2*t := by
    have np' : (0:ℝ)<n := by exact_mod_cast np
    exact mul_pos (mul_pos np' (sq_pos_of_pos dp)) tp
  constructor
  · apply div_nonneg _ dn.le
    exact integral_nonneg (fun ω => sq_nonneg _)
  · have mom := (residual_clock_loss_supremum j S ν cap dp.le (le_refl 0) un).2.2
    change physicalResidualMaximumMoment j S ν u≤1024*n*(d+d^4*u)*(u-0) at mom
    rw [sub_zero] at mom
    apply (div_le_iff₀ dn).mpr
    apply mom.trans
    have first : d+d^4*u≤d+d^4*(32*t) := by gcongr
    have ctrl := mul_le_mul first upper un (by positivity)
    calc 1024*n*(d+d^4*u)*u = (1024*(n:ℝ))*((d+d^4*u)*u) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left ctrl (by positivity)
         _ = _ := by field_simp; ring

/-- If b=O(1/d) and K is bounded below by a fixed multiple of d²,
the entire physical residual window costs o(1) on the scale nd²t_b.
These are precisely the two estimates from the verified empirical barrier. -/
theorem gaussian_residual_vanishes {d b K : ℕ → ℝ} (dg : Tendsto d atTop atTop)
    {c D : ℝ} (cp : 0<c) (Dp : 0<D) (coef : ∀ᶠ n in atTop,0<b n ∧ c*(d n)^2≤K n ∧ b n≤D/d n)
    (j : ∀ n,Fin n → ℕ) (cap : ∀ᶠ n in atTop,∀ i,(j n i:ℝ)≤2*d n)
    (S : ∀ n,Finset (Fin n)) (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] :
    Tendsto (fun n : ℕ => physicalResidualMaximumMoment (j n) (S n) (ν n) (clockTime (16*(b n/K n)))/
       (n*(d n)^2*(b n/K n))) atTop (𝓝 0) := by
  let t i := b i/K i
  let L := D/c
  have inv := (tendsto_inv_atTop_zero (𝕜:=ℝ)).comp dg
  have lim := inv.const_mul (32768*(1+32*L))
  rw [mul_zero] at lim
  apply squeeze_zero' _ _ lim
  all_goals
    filter_upwards [coef,cap,dg.eventually_ge_atTop 1,dg.eventually_ge_atTop (32*L),eventually_gt_atTop (0:ℕ)] with n z jc d1 large np
    have dp : 0<d n := zero_lt_one.trans_le d1
    have kp := (mul_pos cp (sq_pos_of_pos dp)).trans_le z.2.1
    have tp : 0<t n := div_pos z.1 kp
    have bound₀ := div_le_div₀ (div_nonneg Dp.le dp.le) z.2.2 (mul_pos cp (sq_pos_of_pos dp)) z.2.1
    have bd : (d n)^2*t n≤L/d n := (mul_le_mul_of_nonneg_left bound₀ (sq_nonneg (d n))).trans_eq
      (by dsimp [L]; field_simp [cp.ne',dp.ne']; ring)
    have divs : L/d n≤1/32 := (div_le_iff₀ dp).mpr (by linarith only [large])
    have one : 1≤(d n)^2 := one_le_pow₀ d1
    have tiny : 16*t n≤1/2 := by linarith only [bd,divs,mul_le_mul_of_nonneg_right one tp.le]
    have cost := gaussian_residual_price (j n) (S n) (ν n) np dp jc tp tiny
    first | exact cost.1 | apply cost.2.trans
  change 32768*((d n)⁻¹+32*(d n)^2*t n)≤32768*(1+32*L)*(d n)⁻¹
  rw [div_eq_mul_inv] at bd
  linarith only [bd]

end GTAll.Clocks
