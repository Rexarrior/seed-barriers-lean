import GTAll.MiddleMargin

namespace GTAll.ERFixedMargin
open GTAll.ERCenter GTAll.Rows Filter

set_option autoImplicit false

theorem medium_late_margins (c q L β : ℝ) (hc : 0<c) (hq : 0<q) (hβ : β<q)
    (large : 1+16*c/q<L) :
    ∃ ε f : ℝ,0<ε ∧ 0<f ∧ ∀ᶠ d : ℝ in atTop,∀ n : ℕ,d^5≤n → ∀ g,ThresholdLaw c q d g → Monotone g →
    (∀ t : ℕ,L/d^3≤(t:ℝ)/n → (t:ℝ)/n≤ε/d →
      q/16*(d*((t:ℝ)/n))^2≤bin (d/n) t g-((t:ℝ)/n)) ∧
    (∀ t : ℕ,ε/d≤(t:ℝ)/n → (t:ℝ)/n≤β → f≤bin (d/n) t g-((t:ℝ)/n)) := by
  let ε := q/64
  have ep : 0<ε := by dsimp [ε]; positivity
  obtain ⟨K,Kp,late⟩ := choose_late_mean hβ hq
  let m := q*(ε/(3+ε))^2
  have mp : 0<m := by dsimp [m]; positivity
  let f := min (m/2) ((q-β)/2)
  have fp : 0<f := lt_min (half_pos mp) (half_pos (sub_pos.mpr hβ))
  have qL : 16*c<q*L := by
    have h := (div_lt_iff₀ hq).mp (show 16*c/q<L by linarith); linarith only [h,mul_comm L q]
  have lp : 0<L := by linarith [div_pos (mul_pos (by norm_num : (0:ℝ)<16) hc) hq]
  refine ⟨ε,f,ep,fp,?_⟩
  filter_upwards [grid_geometry c q L hc hq large,inverse_small 16 2 (by decide) (q*L) (mul_pos hq lp),
    inverse_small 2 4 (by decide) ε ep,inverse_small K 1 (by decide) (m/2) (half_pos mp)] with d make lim small sizeK
  intro n n5 g law mono
  have geo := make n n5 g law
  have dp : 0<d := by linarith [geo.dn]
  have nn := geo.pop
  have p0 : 0≤d/(n:ℝ) := div_nonneg dp.le nn.le
  have id (t : ℕ) : (t:ℝ)*(d/n)=d*((t:ℝ)/n) := by ring
  constructor
  · intro t lo hi
    have h₁ : L≤d^3*((t:ℝ)/n) := by have h := (div_le_iff₀ (pow_pos dp 3)).mp lo; linarith only [h,mul_comm ((t:ℝ)/n) (d^3)]
    have pop : L*d^2≤t := by
      have h := mul_le_mul_of_nonneg_right lo nn.le
      have base := mul_le_mul_of_nonneg_left n5 (div_nonneg lp.le (pow_nonneg dp.le 3))
      convert base.trans h using 1 <;> field_simp
      ring
    have trial : 16≤q*t := by
      have h := (div_lt_iff₀ (pow_pos dp 2)).mp lim
      nlinarith only [h,mul_le_mul_of_nonneg_left pop hq.le]
    apply middle_drift law dp nn geo.rate.le geo.curv t trial
    · nlinarith only [qL,mul_le_mul_of_nonneg_left h₁ hq.le]
    · have h := (le_div_iff₀ dp).mp hi; dsimp [ε] at h; linarith only [h,mul_comm d ((t:ℝ)/n)]
  · intro t lo hi
    have ex : ε≤(t:ℝ)*(d/n) := by rw [id]; convert (div_le_iff₀ dp).mp lo using 1; ring
    have tn : (2:ℝ)≤t := by
      have h := (div_lt_iff₀ (pow_pos dp 4)).mp small
      have base := mul_le_mul_of_nonneg_left n5 (div_nonneg ep.le dp.le)
      have less := mul_le_mul_of_nonneg_right lo nn.le
      have lower : ε*d^4≤(t:ℝ) := by
        convert base.trans less using 1 <;> field_simp
        ring
      linarith
    have two : 2≤t := by exact_mod_cast tn
    by_cases stop : (t:ℝ)/n≤K/d
    · have qlow := late_two_hit law mono hq.le p0 geo.rate.le t two ep.le ex
      have hz : (t:ℝ)/n≤m/2 := stop.trans (by simpa using sizeK.le)
      change m≤_ at qlow
      exact (min_le_left _ _).trans (by linarith only [qlow,hz])
    · have kx : K≤(t:ℝ)*(d/n) := by rw [id]; convert (div_le_iff₀ dp).mp (le_of_lt (lt_of_not_ge stop)) using 1; ring
      have qlow := late_two_hit law mono hq.le p0 geo.rate.le t two Kp.le kx
      exact (min_le_right _ _).trans (by linarith only [late,qlow,hi])

end GTAll.ERFixedMargin
