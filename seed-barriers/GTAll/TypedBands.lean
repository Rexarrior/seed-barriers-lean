import GTAll.TypedTaylor

namespace GTAll.TypedMargin
open Filter Set GTAll.Prescribed GTAll.ERCenter
set_option autoImplicit false

structure Bands (b₀ b₁ k₀ k₁ d b K : ℝ) : Prop where
  bLow : b₀/d≤b
  bHigh : b≤b₁/d
  kLow : k₀*d^2≤K
  kHigh : K≤k₁*d^2

theorem seed_scale {b₀ b₁ k₀ k₁ d b K : ℝ} (h : Bands b₀ b₁ k₀ k₁ d b K)
    (dp : 0<d) (bp : 0<b₀) (kp : 0<k₀) :
    (b₀^2/(2*k₁))/d^4≤b^2/(2*K) ∧ b^2/(2*K)≤(b₁^2/(2*k₀))/d^4 ∧
    0<b/K ∧ b/K≤(b₁/k₀)/d^3 := by
  have bpos := (div_pos bp dp).trans_le h.bLow
  have kpos := (mul_pos kp (sq_pos_of_pos dp)).trans_le h.kLow
  have k1 : 0<k₁*d^2 := kpos.trans_le h.kHigh
  refine ⟨?_,?_,div_pos bpos kpos,?_⟩
  · have low := div_le_div_of_nonneg_left (sq_nonneg (b₀/d)) (by positivity : 0<2*K)
      (mul_le_mul_of_nonneg_left h.kHigh (by norm_num : (0:ℝ)≤2))
    have main := low.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (div_pos bp dp).le h.bLow 2) (by positivity))
    convert main using 1; ring
  · have low := div_le_div_of_nonneg_left (sq_nonneg b) (by positivity : 0<2*(k₀*d^2)) (show 2*(k₀*d^2)≤2*K by linarith [h.kLow])
    have main := low.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ bpos.le h.bHigh 2) (by positivity))
    convert main using 1; ring
  · have p := div_le_div_of_nonneg_left bpos.le (mul_pos kp (sq_pos_of_pos dp)) h.kLow
    convert p.trans (div_le_div_of_nonneg_right h.bHigh (by positivity)) using 1; ring

theorem early_control (L b₀ b₁ k₀ k₁ γ : ℝ) (lp : 0<L) (bp : 0<b₀) (kp : 0<k₀) (k1 : 0<k₁) (gp : 0<γ) :
    ∀ᶠ d : ℝ in atTop,∀ b K,Bands b₀ b₁ k₀ k₁ d b K → ∀ (F : ℝ → ℝ),ContDiff ℝ 3 F →
      F 0=0 → deriv F 0=1-b → iteratedDeriv 2 F 0=K →
      (∀ z∈Icc 0 1,|iteratedDeriv 3 F z|≤64*d^3) → ∀ z∈Icc 0 (L/d^3),
      F z≤γ/8 ∧ |F z-z+b*z-K*z^2/2|≤γ*(b^2/(2*K))/8 := by
  let a := b₀^2/(2*k₁)
  let T := L+k₁*L^2/2+32*L^3
  have ap : 0<a := by dsimp [a]; positivity
  filter_upwards [eventually_ge_atTop (1:ℝ),inverse_small L 3 (by decide) 1 zero_lt_one,
    inverse_small T 3 (by decide) (γ/8) (by positivity),
    inverse_small (32*L^3) 2 (by decide) (γ*a/8) (by positivity)] with d d1 zone small err
  intro b K h F sm f0 f1 f2 f3 z hz
  have dp : 0<d := by linarith
  have bpos := (div_pos bp dp).trans_le h.bLow
  have kpos := (mul_pos kp (sq_pos_of_pos dp)).trans_le h.kLow
  have bounds := seed_scale h dp bp kp
  have raw := quadratic_error sm f0 f1 f2 (by positivity : 0≤64*d^3) f3 ⟨hz.1,hz.2.trans zone.le⟩
  have cube := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.1 hz.2 3) (by positivity : 0≤32*d^3)
  have cap : 64*d^3*z^3/2≤32*L^3/d^6 := by
    convert cube using 1 <;> field_simp <;> ring
  have quad := mul_le_mul h.kHigh (pow_le_pow_left₀ hz.1 hz.2 2) (sq_nonneg z) (by positivity)
  have qbound : K*z^2≤k₁*L^2/d^4 := by convert quad using 1; field_simp; ring
  have p₄ := div_le_div_of_nonneg_left (by positivity : 0≤k₁*L^2) (pow_pos dp 3) (pow_le_pow_right₀ d1 (show 3≤4 by decide))
  have p₆ := div_le_div_of_nonneg_left (by positivity : 0≤32*L^3) (pow_pos dp 3) (pow_le_pow_right₀ d1 (show 3≤6 by decide))
  refine ⟨?_,(raw.trans cap).trans ?_⟩
  · apply le_trans _ small.le
    dsimp [T]; linarith only [(abs_le.mp raw).2,cap,qbound,p₄,p₆,mul_nonneg bpos.le hz.1,hz.2,
      show (L+k₁*L^2/2+32*L^3)/d^3=L/d^3+(k₁*L^2/d^3)/2+32*L^3/d^3 by ring]
  · have low := mul_le_mul_of_nonneg_left bounds.1 (by positivity : 0≤γ/8)
    have est := div_le_div_of_nonneg_right err.le (pow_nonneg dp.le 4)
    change 32*L^3/d^2/d^4≤γ*a/8/d^4 at est
    change γ/8*(a/d^4)≤_ at low
    have cost : γ*a/8/d^4≤γ*(b^2/(2*K))/8 := by convert low using 1 <;> ring
    convert est.trans cost using 1; ring

end GTAll.TypedMargin
