import GTAll.EarlyMargin

namespace GTAll.ERFixedMargin

open GTAll.ERCenter GTAll.Rows Filter GTAll

set_option autoImplicit false

/-- Mean queue margins directly at every target seed size. The exact maximizing
    integer rank handles the lower test without any rounding of a stationary time. -/
theorem early_reference_margins (c q L γ : ℝ) (hc : 0<c) (hq : 0<q) (hγ : 0<γ) (large : 1+16*c/q<L) :
    ∀ᶠ d : ℝ in atTop,∀ n : ℕ,d^5≤n → ∀ g,ThresholdLaw c q d g →
    let A := seedFraction c (s g) d
    let Q := fun t => bin (d/n) t g
    let margin := γ*c^2*n/(16*d^4)
    (∀ a : ℝ,(1+γ)*n*A≤a → ∀ t≤cutoff L n d,margin≤a+(n-a)*Q t-t) ∧
      ∃ k≤cutoff L n d,∀ a : ℝ,a≤(1-γ)*n*A → a+(n-a)*Q k-k≤ -margin := by
  obtain ⟨K,K0,peak⟩ := peak_first_order c q L hc hq large
  filter_upwards [peak,grid_geometry c q L hc hq large,inverse_small (2*L) 2 (by decide) (1/2) (by norm_num),
    inverse_small K 2 (by decide) (γ*c^2/8) (by positivity),inverse_small 1 1 (by decide) _ (half_pos hq)] with d pk gg small err qs
  intro n n5 g law
  obtain ⟨k,maxK,diff⟩ := pk n n5 g law
  have geom := gg n n5 g law
  have dp : 0<d := by linarith [geom.dn]
  have nn := geom.pop
  have s0 := (half_pos hq).trans_le geom.curv
  have s2 := (le_abs_self (s g)).trans (coefficient_range law hc dp (by simpa using qs.le)).2
  let A := seedFraction c (s g) d
  let e := γ*c^2*n/(16*d^4)
  have lowA : c^2/(4*d^4)≤A := by
    dsimp [A,seedFraction]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith only [mul_le_mul_of_nonneg_right s2 (pow_nonneg dp.le 4)])
  have signal : 4*e≤γ*n*A := by
    convert mul_le_mul_of_nonneg_left lowA (mul_nonneg hγ.le nn.le) using 1; dsimp [e]; ring
  have error : n*K/d^6≤2*e := by
    convert mul_le_mul_of_nonneg_left err.le (div_nonneg nn.le (pow_nonneg dp.le 4)) using 1 <;> dsimp [e] <;> ring
  have loc : |height n (d/n) g k-n*A|≤2*e := diff.trans error
  have ep : 0<e := by dsimp [e]; positivity
  have Qb (t : ℕ) (ht : t≤cutoff L n d) : bin (d/n) t g≤1/2 := (grid_response_bound law geom t ht).2.1.trans small.le
  change (∀ a : ℝ,(1+γ)*n*A≤a → ∀ t≤cutoff L n d,e≤a+(n-a)*bin (d/n) t g-t) ∧ _
  constructor
  · intro a ha t ht
    have big : 2*e≤a-height n (d/n) g t := by nlinarith only [ha,signal,(abs_le.mp loc).2,maxK.2 t ht]
    rw [meanQueue_seed _ _ _ _ (by linarith [Qb t ht])]
    change e≤(1-bin (d/n) t g)*(a-height n (d/n) g t)
    have m := mul_le_mul (show (1/2:ℝ)≤1-bin (d/n) t g by linarith [Qb t ht]) big
      (by positivity : 0≤2*e) (by linarith [Qb t ht])
    linarith
  · refine ⟨k,maxK.1,?_⟩
    intro a ha
    change a≤(1-γ)*n*A at ha
    have big : 2*e≤height n (d/n) g k-a := by nlinarith only [ha,signal,(abs_le.mp loc).1]
    have m := mul_le_mul (show (1/2:ℝ)≤1-bin (d/n) k g by linarith [Qb k maxK.1]) big
      (by positivity : 0≤2*e) (by linarith [Qb k maxK.1])
    rw [meanQueue_seed _ _ _ _ (by linarith [Qb k maxK.1])]
    change (1-bin (d/n) k g)*(a-height n (d/n) g k)≤ -e
    linarith only [m,show (1-bin (d/n) k g)*(a-height n (d/n) g k)= -((1-bin (d/n) k g)*(height n (d/n) g k-a)) by ring]

end GTAll.ERFixedMargin
