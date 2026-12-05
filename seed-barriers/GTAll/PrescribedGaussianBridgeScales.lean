import GTAll.PrescribedLateComparisonScale
import GTAll.PrescribedWindowGaussianSeed
import GTAll.ClockTileTimes

namespace GTAll.Prescribed
open Real Filter Topology Finset GTAll.ClockMargins GTAll.Clocks

/-- The actual Gaussian comparison horizon is small on the d² scale.
The two original cutoffs and their ordering are retained exactly. -/
theorem gaussian_comparison_horizon {d K b : ℕ → ℝ} {lo hi : ℝ} (lp : 0<lo) (up : 0<hi)
    (dg : Tendsto d atTop atTop) (sparse : Tendsto (fun n : ℕ => (d n)^4/n) atTop (𝓝 0))
    (coeff : ∀ᶠ n in atTop,lo*(d n)^2≤K n ∧ K n≤hi*(d n)^2)
    (bp : ∀ᶠ n in atTop,0<b n) (bz : Tendsto b atTop (𝓝 0)) :
    let J (n : ℕ) := (d n)^2+log ((n:ℝ)+2)
    let h n := (K n*J n/n)^((6:ℝ)⁻¹)/K n
    let t n := b n/K n
    let u n := clockTime (16*t n)
    let r n := max (h n) (u n)
    Tendsto (fun n => (d n)^2*r n) atTop (𝓝 0) ∧
      ∀ ε>0,∀ᶠ n in atTop,16*t n≤1/2 ∧ r n≤ε/d n ∧ 16*r n≤1/2 := by
  intro J h t u r
  have d1 := dg.eventually_ge_atTop 1
  have kk : ∀ᶠ n in atTop,lo≤K n ∧ 0<K n := by
    filter_upwards [coeff,d1] with n kc large
    have one := one_le_pow₀ (n:=2) large
    have le := (le_mul_of_one_le_right lp.le one).trans kc.1
    exact ⟨le,lp.trans_le le⟩
  have tz : Tendsto t atTop (𝓝 0) := by
    apply squeeze_zero' ((bp.and kk).mono fun _ x => div_nonneg x.1.le x.2.2.le) _
      (by simpa only [zero_div] using bz.div_const lo)
    exact (bp.and kk).mono fun n x => div_le_div_of_nonneg_left x.1.le lp x.2.1
  have half := (tz.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/32))).mono
    (fun n v => show 16*t n≤1/2 by linarith)
  have iz := (bz.const_mul 32).div_const lo
  simp only [mul_zero,zero_div] at iz
  have uz : Tendsto (fun n => (d n)^2*u n) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ iz
    · filter_upwards [bp,kk,half] with n bpos kc hl
      exact mul_nonneg (sq_nonneg _) (clock_inverse (mul_nonneg (by norm_num) (div_nonneg bpos.le kc.2.le)) hl (by norm_num : (1/2:ℝ)<1)).1
    · filter_upwards [bp,kk,half,coeff] with n bpos kc hl c
      have bound := (clock_inverse (mul_nonneg (by norm_num) (div_nonneg bpos.le kc.2.le)) hl (by norm_num : (1/2:ℝ)<1)).2.2
      refine (mul_le_mul_of_nonneg_left bound (sq_nonneg (d n))).trans ?_
      change (d n)^2*(16*(b n/K n)/(1-1/2))≤32*b n/lo
      rw [show (d n)^2*(16*(b n/K n)/(1-1/2))=32*b n*(d n)^2/K n by ring]
      apply (div_le_div_iff₀ kc.2 lp).mpr
      nlinarith only [mul_le_mul_of_nonneg_left c.1 (mul_nonneg (by norm_num : (0:ℝ)≤32) bpos.le)]
  have hz := (physical_bridge_start_small lp up dg sparse coeff).2
  have rz : Tendsto (fun n => (d n)^2*r n) atTop (𝓝 0) := by
    simpa only [r,max_self,mul_max_of_nonneg _ _ (sq_nonneg _)] using hz.max uz
  refine ⟨rz,?_⟩
  intro ε ep
  filter_upwards [d1,half,bp,kk,rz.eventually (gt_mem_nhds ep),
    rz.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/32))] with n large early bpos kc cut small
  have dp := zero_lt_one.trans_le large
  have un := (clock_inverse (mul_nonneg (by norm_num) (div_nonneg bpos.le kc.2.le)) early (by norm_num : (1/2:ℝ)<1)).1
  have rn : 0≤r n := un.trans (le_max_right _ _)
  have ds := mul_le_mul_of_nonneg_right large dp.le
  have dd : d n≤(d n)^2 := by nlinarith only [ds]
  have dr := mul_le_mul_of_nonneg_right dd rn
  have one := mul_le_mul_of_nonneg_right large rn
  exact ⟨early,(le_div_iff₀ dp).mpr (by linarith only [cut,dr]),by linarith only [small,one,dr]⟩

/-- Under the degree band the complete physical bridge price is bounded
by a constant over Λ, even for arbitrarily slowly diverging Λ. -/
theorem gaussian_bridge_rate_on_degree_list {n : ℕ} (j : Fin n → ℕ) {C d K b lo D Λ X : ℝ}
    (d1 : 1≤d) (lp : 0<lo) (Dp : 0≤D) (bp : 0≤b) (small : b≤D/d)
    (coef : lo*d^2≤K) (large : 1≤Λ) (Xn : 0≤X)
    (env : ∀ i,|(j i:ℝ)-d|≤C*sqrt d) :
    ((1+d⁻¹)+(d^2/K)*b+X*(univ.image j).card*b)/Λ+b^2/(d^2*Λ^2)≤
      (2+D/lo+X*(2*|C|+1)*D+D^2)/Λ := by
  have dp := zero_lt_one.trans_le d1
  have kp := (mul_pos lp (sq_pos_of_pos dp)).trans_le coef
  have Lp := zero_lt_one.trans_le large
  have ds : sqrt d≤d := (sqrt_le_iff).mpr ⟨dp.le,by nlinarith only [mul_le_mul_of_nonneg_right d1 dp.le]⟩
  have r := occupied_degree_count j (mul_nonneg (abs_nonneg C) (sqrt_nonneg d))
    (fun i => (env i).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (sqrt_nonneg d)))
  have count : ((univ.image j).card:ℝ)≤(2*|C|+1)*d := by
    nlinarith only [r,mul_le_mul_of_nonneg_left ds (abs_nonneg C),d1]
  have bD := small.trans (div_le_self Dp d1)
  have term := mul_le_mul count small bp (by positivity : 0≤(2*|C|+1)*d)
  have term' : ((univ.image j).card:ℝ)*b≤(2*|C|+1)*D := term.trans_eq (by field_simp; ring)
  have kr : d^2/K≤1/lo := (div_le_div_iff₀ kp lp).mpr (by linarith only [coef])
  have Kb := mul_le_mul kr bD bp (by positivity)
  have id : d⁻¹≤1 := inv_le_one_of_one_le₀ d1
  have upper : (1+d⁻¹)+(d^2/K)*b+X*(univ.image j).card*b≤2+D/lo+X*(2*|C|+1)*D := by
    have cb : d^2/K*b≤D/lo := Kb.trans_eq (by ring)
    have tb := mul_le_mul_of_nonneg_left term' Xn
    calc _ ≤ (1+1)+D/lo+X*(((2*|C|+1)*D)) := by nlinarith only [id,cb,tb]
         _ = _ := by ring
  have denom : Λ≤d^2*Λ^2 := by
    calc Λ≤Λ^2 := by nlinarith only [mul_le_mul_of_nonneg_right large Lp.le]
         _ ≤ _ := le_mul_of_one_le_left (sq_nonneg Λ) (one_le_pow₀ d1)
  have tail := (div_le_div_of_nonneg_right (pow_le_pow_left₀ bp bD 2) (by positivity : 0≤d^2*Λ^2)).trans
    (div_le_div_of_nonneg_left (sq_nonneg D) Lp denom)
  exact (add_le_add (div_le_div_of_nonneg_right upper Lp.le) tail).trans_eq (by ring)
end GTAll.Prescribed
