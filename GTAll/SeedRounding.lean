import GTAll.EarlyMargin

namespace GTAll.ERFixedMargin

open Filter GTAll.ERCenter
set_option autoImplicit false

noncomputable def lowerReference (x γ : ℝ) := ⌊(1-γ/2)*x⌋₊
noncomputable def upperReference (x γ : ℝ) := ⌈(1+γ/2)*x⌉₊

theorem reference_rounding {x γ : ℝ} (x0 : 0≤x) (g0 : 0≤γ) (g1 : γ≤1) :
    let lo := (lowerReference x γ:ℝ)
    let hi := (upperReference x γ:ℝ)
    0≤(1-γ/2)*x-lo ∧ (1-γ/2)*x-lo<1 ∧
    0≤hi-(1+γ/2)*x ∧ hi-(1+γ/2)*x<1 ∧
    (∀ a : ℕ,(a:ℝ)≤(1-γ)*x → a≤lowerReference x γ) ∧
    (∀ a : ℕ,(1+γ)*x≤a → upperReference x γ≤a) := by
  have l : 0≤(1-γ/2)*x := mul_nonneg (by linarith) x0
  have h : 0≤(1+γ/2)*x := mul_nonneg (by linarith) x0
  refine ⟨sub_nonneg.mpr (Nat.floor_le l),by unfold lowerReference; linarith only [Nat.sub_one_lt_floor ((1-γ/2)*x)],
    sub_nonneg.mpr (Nat.le_ceil _),by unfold upperReference; linarith only [Nat.ceil_lt_add_one h],?_,?_⟩
  · intro a ha; apply Nat.le_floor; exact ha.trans (mul_le_mul_of_nonneg_right (by linarith) x0)
  · intro a ha; apply Nat.ceil_le.mpr; exact (mul_le_mul_of_nonneg_right (by linarith) x0).trans ha

theorem reference_relative_rounding (c q : ℝ) (hc : 0<c) (hq : 0<q) {γ : ℝ} (g0 : 0≤γ) (g1 : γ≤1)
    (ε : ℝ) (ep : 0<ε) :
    ∀ᶠ d : ℝ in atTop,∀ n : ℕ,d^5≤n → ∀ g,ThresholdLaw c q d g →
      let x := n*seedFraction c (s g) d
      1<ε*x ∧ |(lowerReference x γ:ℝ)-(1-γ/2)*x|≤ε*x ∧
      |(upperReference x γ:ℝ)-(1+γ/2)*x|≤ε*x := by
  filter_upwards [eventually_ge_atTop (1:ℝ),inverse_small 1 1 (by decide) _ (half_pos hq),
    inverse_small 4 1 (by decide) (ε*c^2) (by positivity)] with d d1 qs small
  intro n n5 g law
  let x := n*seedFraction c (s g) d
  have dp : 0<d := by linarith
  have nn := (pow_pos dp 5).trans_le n5
  have coeff := coefficient_range law hc dp (by simpa using qs.le)
  have sp := (half_pos hq).trans_le coeff.1
  have s2 := (le_abs_self _).trans coeff.2
  have lower : c^2/(4*d^4)≤seedFraction c (s g) d := div_le_div_of_nonneg_left (sq_nonneg _)
    (by positivity) (by nlinarith only [mul_le_mul_of_nonneg_right s2 (pow_nonneg dp.le 4)])
  have xlow : c^2*d/4≤x := by
    convert mul_le_mul n5 lower (div_nonneg (sq_nonneg _) (by positivity)) nn.le using 1; field_simp; ring
  have xp : 0≤x := (by positivity : 0≤c^2*d/4).trans xlow
  have ds : 4<ε*c^2*d := (div_lt_iff₀ dp).mp (by simpa using small)
  have big : 1<ε*x := by nlinarith only [ds,mul_le_mul_of_nonneg_left xlow ep.le]
  have round := reference_rounding xp g0 g1
  refine ⟨big,?_,?_⟩
  · rw [abs_of_nonpos (by linarith only [round.1]: (lowerReference x γ:ℝ)-(1-γ/2)*x≤0)]
    change -((lowerReference x γ:ℝ)-(1-γ/2)*x)≤ε*x
    linarith only [round.2.1,big]
  · rw [abs_of_nonneg round.2.2.1]; exact round.2.2.2.1.le.trans big.le

end GTAll.ERFixedMargin
