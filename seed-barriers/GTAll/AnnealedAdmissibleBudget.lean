import GTAll.AnnealedFirstMaximizer
import GTAll.EarlyMargin

namespace GTAll.ERCenter
open Filter Real GTAll.Rows GTAll.ERFixedMargin

/-- The true width is at most a fixed multiple of n/d⁵ once n≥d⁷.
This keeps every fixed shifted budget inside [0,n] eventually. -/
theorem width_budget_envelope {n d q q₀ : ℝ} (dp : 0<d) (qp : 0<q₀) (qq : q₀≤q) (n7 : d^7≤n) :
    sqrt (n/(q*d^3)) ≤ n/(sqrt q₀*d^5) := by
  have np := (pow_pos dp 7).trans_le n7
  have qp' := qp.trans_le qq
  have rp := sqrt_pos.mpr qp
  have root := sq_sqrt qp.le
  have qden : 0<q*d^3 := mul_pos qp' (pow_pos dp 3)
  have ratio := div_nonneg np.le qden.le
  have rb : n/(q*d^3)≤n/(q₀*d^3) := div_le_div_of_nonneg_left np.le
    (mul_pos qp (pow_pos dp 3)) (mul_le_mul_of_nonneg_right qq (pow_nonneg dp.le 3))
  have big : n/(q₀*d^3)≤(n/(sqrt q₀*d^5))^2 := by
    rw [div_pow,mul_pow,root,←pow_mul]
    apply (div_le_div_iff₀ (mul_pos qp (pow_pos dp 3)) (mul_pos qp (pow_pos dp _))).mpr
    convert mul_le_mul_of_nonneg_right n7 (mul_nonneg np.le (mul_nonneg qp.le (pow_nonneg dp.le 3))) using 1 <;> ring
  exact (sq_le_sq₀ (sqrt_nonneg _) (div_nonneg np.le (mul_nonneg rp.le (pow_nonneg dp.le 5)))).mp
    ((sq_sqrt ratio).le.trans (rb.trans big))

theorem shifted_seed_budget_admissible (c q₀ L x : ℝ) (cp : 0<c) (qp : 0<q₀) (large : 1+16*c/q₀<L) :
    ∀ᶠ d : ℝ in atTop,∀ n : ℕ,d^7≤n → ∀ g : ℕ → ℝ,ThresholdLaw c q₀ d g →
    ∀ q : ℝ,q₀≤q →
    let M := cutoff L n d
    let k := firstGridMax (height n (d/n) g) M
    let C := height n (d/n) g k
    let w := sqrt (n/(q*d^3))
    0≤C+x*w ∧ C+x*w≤n := by
  obtain ⟨K,Kp,peak⟩ := peak_first_order c q₀ L cp qp large
  let A := |x|/sqrt q₀
  classical
  filter_upwards [peak,grid_geometry c q₀ L cp qp large,eventually_ge_atTop (1:ℝ),
    inverse_small K 2 (by decide) (c^2/8) (by positivity),
    inverse_small A 1 (by decide) (c^2/8) (by positivity),
    inverse_small A 5 (by decide) (1/2) (by norm_num),
    inverse_small L 3 (by decide) (1/2) (by norm_num)] with d P G d1 ke ae ap lp
  intro n n7 g law q qq M k C w
  have dp := zero_lt_one.trans_le d1
  have np := (pow_pos dp 7).trans_le n7
  have n5 := (pow_le_pow_right₀ d1 (by decide : 5≤7)).trans n7
  have geom := G n n5 g law
  have h := Nat.find_spec (exists_grid_maximizer (height n (d/n) g) M)
  change Maximizes (height n (d/n) g) M k at h
  obtain ⟨j,hj,approx⟩ := P n n5 g law
  have eq : height n (d/n) g j=C := le_antisymm (h.2 _ hj.1) (hj.2 _ h.1)
  rw [eq] at approx
  have sp := (half_pos qp).trans_le geom.curv
  have s2 : s g≤2 := by dsimp [s,delta]; rw [law.zero]; linarith [(law.support 1).1,(law.support 2).2]
  have frac : c^2/(4*d^4)≤seedFraction c (s g) d := by
    unfold seedFraction
    apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_right s2 (pow_nonneg dp.le 4)]
  have scale := div_nonneg np.le (pow_nonneg dp.le 4)
  have er := mul_le_mul_of_nonneg_right ke.le scale
  have sh := mul_le_mul_of_nonneg_right (by simpa only [pow_one] using ae.le) scale
  have lower : n*(c^2/8)/d^4≤C := by
    linarith only [(abs_le.mp approx).1,mul_le_mul_of_nonneg_left frac np.le,er,
      show K/d^2*(n/d^4)=n*K/d^6 by ring,show c^2/8*(n/d^4)=n*(c^2/8)/d^4 by ring,
      show n*(c^2/(4*d^4))=2*(n*(c^2/8)/d^4) by ring]
  have smallShift : |x*w|≤A*n/d^5 := by
    rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (width_budget_envelope dp qp qq n7) (abs_nonneg x)).trans_eq (by dsimp only [A]; ring)
  have upperShift : A*n/d^5≤(n:ℝ)/2 := by
    nlinarith only [mul_le_mul_of_nonneg_right ap.le np.le,
      show A/d^5*(n:ℝ)=A*n/d^5 by ring]
  have loShift : A*n/d^5≤n*(c^2/8)/d^4 := by
    convert sh using 1 <;> ring
  let Q := bin (d/n) k g
  have Q0 : 0≤Q := (grid_response_bound law geom k h.1).1
  have Q1 : Q<1 := no_marks _ (div_nonneg dp.le np.le) geom.rate k g law.zero (fun i => (law.support i).2)
  have kn := (div_le_iff₀ np).mp ((geom.zone k h.1).trans lp.le)
  have Ck : C≤k := by
    change ((k:ℝ)-n*Q)/(1-Q)≤k
    apply (div_le_iff₀ (sub_pos.mpr Q1)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right (show (k:ℝ)≤n by linarith only [np,kn]) Q0]
  exact ⟨by linarith only [(abs_le.mp smallShift).1,loShift,lower],
    by linarith only [(abs_le.mp smallShift).2,upperShift,Ck,kn]⟩

end GTAll.ERCenter
