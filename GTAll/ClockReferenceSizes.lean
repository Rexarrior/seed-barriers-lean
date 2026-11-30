import GTAll.ClockWindows
import GTAll.SeedRounding

namespace GTAll.ClockMargins
open Filter GTAll.ERCenter GTAll.ERFixedMargin
set_option autoImplicit false

/-- Both actual integer reference sizes are positive admissible seed sizes,
    uniformly in every list satisfying the original coefficient bands. -/
theorem reference_sizes (a B γ : ℝ) (ap : 0<a) (gp : 0<γ) (g1 : γ≤1) :
    ∀ᶠ d : ℝ in atTop,∀ (n : ℕ) (A : ℝ),d^5≤n → a/d^4≤A → A≤B/d^4 →
      let lo := lowerReference (n*A) γ
      let hi := upperReference (n*A) γ
      0<lo ∧ 0<hi ∧ lo≤n ∧ hi≤n ∧
      (lo:ℝ)/n≤(1-γ/2)*A ∧ (1+γ/2)*A≤(hi:ℝ)/n ∧
      (lo:ℝ)≤(2*B+1)*n/d^4 ∧ (hi:ℝ)≤(2*B+1)*n/d^4 ∧
      (∀ k : ℕ,(k:ℝ)≤(1-γ)*n*A → k≤lo) ∧ (∀ k : ℕ,(1+γ)*n*A≤k → hi≤k) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (4/a),
    inverse_small (2*B+1) 4 (by decide) 1 zero_lt_one] with d d1 large tiny
  intro n A pop al ah
  have dp : 0<d := by linarith
  have np := (pow_pos dp 5).trans_le pop
  have Ap := (div_pos ap (pow_pos dp 4)).trans_le al
  let x := (n:ℝ)*A
  let lo := lowerReference x γ
  let hi := upperReference x γ
  have xlow : a*d≤x := by
    convert mul_le_mul pop al (div_nonneg ap.le (pow_nonneg dp.le 4)) np.le using 1; field_simp; ring
  have xhigh := mul_le_mul_of_nonneg_left ah np.le
  have big : 4≤x := ((div_le_iff₀ ap).mp large).trans (by simpa [mul_comm] using xlow)
  have x0 : 0≤x := (mul_pos np Ap).le
  have ref := reference_rounding x0 gp.le g1
  have rlo : 0≤(1-γ/2)*x-(lo:ℝ) := ref.1
  have rhi : (1+γ/2)*x≤(hi:ℝ) := sub_nonneg.mp ref.2.2.1
  have erhi : (hi:ℝ)-(1+γ/2)*x<1 := ref.2.2.2.1
  have loPos : 0<(lo:ℝ) := by
    have h := mul_le_mul_of_nonneg_right (by linarith : (1:ℝ)/2≤1-γ/2) x0
    have loErr : (1-γ/2)*x-(lo:ℝ)<1 := ref.2.1
    nlinarith only [loErr,h,big]
  have hiPos : 0<(hi:ℝ) := by
    have h := mul_le_mul_of_nonneg_right (by linarith : (1:ℝ)≤1+γ/2) x0
    nlinarith only [rhi,h,big]
  have a1 : 1≤(n:ℝ)/d^4 := (one_le_div (pow_pos dp 4)).mpr ((pow_le_pow_right₀ d1 (by decide : 4≤5)).trans pop)
  have scale : (2*B+1)*n/d^4<n := by
    convert mul_lt_mul_of_pos_right tiny np using 1 <;> ring
  have hiBound : (hi:ℝ)≤(2*B+1)*n/d^4 := by
    have twice := mul_le_mul_of_nonneg_right (by linarith : 1+γ/2≤2) x0
    change x≤(n:ℝ)*(B/d^4) at xhigh
    nlinarith only [erhi,twice,xhigh,a1,show (2*B+1)*n/d^4=2*((n:ℝ)*(B/d^4))+n/d^4 by ring]
  have loBound : (lo:ℝ)≤(2*B+1)*n/d^4 := by
    have h := mul_le_mul_of_nonneg_right (by linarith : 1-γ/2≤1+γ/2) x0
    linarith only [rlo,rhi,h,hiBound]
  refine ⟨by exact_mod_cast loPos,by exact_mod_cast hiPos,by exact_mod_cast (loBound.trans scale.le),
    by exact_mod_cast (hiBound.trans scale.le),?_,?_,loBound,hiBound,?_,?_⟩
  · apply (div_le_iff₀ np).mpr; dsimp [x,lo] at *; linarith only [ref.1]
  · apply (le_div_iff₀ np).mpr; dsimp [x,hi] at *; linarith only [ref.2.2.1]
  · intro k sk; apply ref.2.2.2.2.1; convert sk using 1; dsimp [x]; ring
  · intro k sk; apply ref.2.2.2.2.2; convert sk using 1; dsimp [x]; ring

theorem large_budgets (ρ L : ℝ) (rp : 0<ρ) (lp : 0<L) :
    ∀ᶠ d : ℝ in atTop,∀ n : ℕ,d^5≤n →
      1≤ρ*n/d^3 ∧ (∀ s : ℝ,L/d^3≤s → 1≤ρ*n*d^3*s^2) ∧ 1≤ρ*n*d := by
  let b := min ρ (ρ*L^2)
  have b0 : 0<b := lt_min rp (by positivity)
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (1/b)] with d d1 top
  intro n pop
  have dp : 0<d := by linarith
  have np := (pow_pos dp 5).trans_le pop
  have small : 1≤b*d := by simpa [mul_comm] using (div_le_iff₀ b0).mp top
  have nd : d≤(n:ℝ)/d^3 := by
    apply (le_div_iff₀ (pow_pos dp 3)).mpr
    convert (pow_le_pow_right₀ d1 (by decide : 4≤5)).trans pop using 1; ring
  have base := small.trans (mul_le_mul (min_le_left ρ (ρ*L^2)) nd dp.le rp.le)
  refine ⟨by convert base using 1; ring,?_,?_⟩
  · intro s lo
    have sq := pow_le_pow_left₀ (div_pos lp (pow_pos dp 3)).le lo 2
    have first := small.trans (mul_le_mul (min_le_right ρ (ρ*L^2)) nd dp.le (by positivity))
    apply first.trans; convert mul_le_mul_of_nonneg_left sq (by positivity : 0≤ρ*n*d^3) using 1; field_simp; ring
  · have cap : (n:ℝ)/d^3≤n*d := (div_le_self np.le (one_le_pow₀ d1)).trans (le_mul_of_one_le_right np.le d1)
    exact base.trans (by convert mul_le_mul_of_nonneg_left cap rp.le using 1; ring)
end GTAll.ClockMargins
