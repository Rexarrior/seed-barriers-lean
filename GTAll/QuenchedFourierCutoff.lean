import GTAll.DeadlineMaskRates
namespace GTAll.Quenched
open Real Filter Topology

/-- The integer Fourier cut pays the two manuscript rates separately. -/
theorem rounded_fourier_prices {y ℓ C E δ energy : ℝ} (yg : 1≤y)
    (_ln : 0≤ℓ) (_cn : 0≤C) (en : 0≤E) (dn : 0≤δ)
    (read : δ≤C*ℓ/y^4) (high : energy≤E*ℓ^2) :
    let j := ⌊y⌋₊
    1≤j ∧ (j:ℝ)*(j+1:ℝ)*δ≤2*C*ℓ/y^2 ∧ energy/(j+1:ℝ)≤E*ℓ^2/y := by
  intro j
  have low : (j:ℝ)≤y := Nat.floor_le (zero_le_one.trans yg)
  have up : y≤(j:ℝ)+1 := (Nat.lt_floor_add_one y).le
  have yp : 0<y := zero_lt_one.trans_le yg
  have j1 : (j:ℝ)+1≤2*y := by linarith only [low,yg]
  have weight := mul_le_mul low j1 (show 0≤(j:ℝ)+1 by positivity) yp.le
  refine ⟨(Nat.le_floor (by simpa using yg : ((1:ℕ):ℝ)≤y)),?_,?_⟩
  · exact (mul_le_mul weight read dn (by positivity)).trans_eq (by field_simp; ring)
  · exact (div_le_div_of_nonneg_right high (by positivity)).trans
      (div_le_div_of_nonneg_left (mul_nonneg en (sq_nonneg _)) yp up)

/-- The two rates at the cut floor(d^(1/4)) both vanish on the
manuscript's open degree window. -/
theorem original_fourier_cutoff_rates {d : ℕ → ℝ} (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0)) :
    let y (n : ℕ) := (d n)^((4:ℝ)⁻¹)
    Tendsto (fun n : ℕ => log n/(y n)^2) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => (log n)^2/y n) atTop (𝓝 0) := by
  intro y
  have raw := (deadline_mask_small_terms 8 pos lower upper).1
  have fourth := ((Real.continuous_rpow_const (by norm_num : 0≤(4:ℝ)⁻¹)).tendsto 0).comp raw
  rw [Real.zero_rpow (by norm_num : (4:ℝ)⁻¹≠0)] at fourth
  have rate : Tendsto (fun n : ℕ => (log n)^2/y n) atTop (𝓝 0) := by
    refine fourth.congr' ?_
    filter_upwards [pos] with n dp
    have yp := Real.rpow_pos_of_pos dp ((4:ℝ)⁻¹)
    have id : (y n)^4=d n := Real.rpow_inv_natCast_pow dp.le (by decide : 4≠0)
    change ((log n)^8/d n)^((4:ℝ)⁻¹)=(log n)^2/y n
    rw [show (log n)^8/d n=((log n)^2/y n)^4 by rw [div_pow,id]; ring]
    exact Real.pow_rpow_inv_natCast (div_nonneg (sq_nonneg _) yp.le) (by decide : 4≠0)
  refine ⟨squeeze_zero' ?_ ?_ rate,rate⟩
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) (sq_nonneg _)
  · have ns : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have dg := (component_window_rates pos lower upper).1
    filter_upwards [(Real.tendsto_log_atTop.comp ns).eventually_ge_atTop 1,dg.eventually_ge_atTop 1] with n lg large
    change 1≤log n at lg
    have y1 : 1≤y n := Real.one_le_rpow large (by norm_num)
    have yp : 0<y n := zero_lt_one.trans_le y1
    have ln : 0≤log n := zero_le_one.trans lg
    apply (div_le_div_iff₀ (sq_pos_of_pos yp) yp).mpr
    have price := mul_le_mul lg y1 (by norm_num : (0:ℝ)≤1) ln
    have paid := mul_le_mul_of_nonneg_left price (mul_nonneg ln yp.le)
    nlinarith only [paid]
end GTAll.Quenched
