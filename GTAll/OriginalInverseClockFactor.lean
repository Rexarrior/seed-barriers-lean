import GTAll.DeadlineMaskRates
import GTAll.NormalizedEntry

namespace GTAll.Energy
open Filter Topology Real

/-- Exponential upper bound for an actual inverse component-survival
factor at every rank up to twice the cap. -/
theorem inverse_survival_clock_bound {p D : ℝ} (pn : 0≤p) (ph : p≤1/2)
    {b z h : ℕ} (size : (z:ℝ)≤D) (rank : h≤2*b) :
    (survivalFactor p z h)⁻¹≤exp (4*(b:ℝ)*p*D) := by
  have pp : 0<1-p := by linarith
  have near := one_sub_inv_le_log_of_pos pp
  have bound : (1-p)⁻¹≤1+2*p := by
    rw [inv_eq_one_div,div_le_iff₀ pp]
    nlinarith only [mul_nonneg pn (sub_nonneg.mpr ph)]
  have loglo : -2*p≤log (1-p) := by linarith only [near,bound]
  have id : survivalFactor p z h=exp (((z*h:ℕ):ℝ)*log (1-p)) := by
    rw [survivalFactor,Real.exp_nat_mul,exp_log pp]
  rw [id,←exp_neg]
  apply exp_le_exp.mpr
  have hr : (h:ℝ)≤2*b := by exact_mod_cast rank
  have cost := mul_le_mul_of_nonneg_left loglo (show 0≤(z:ℝ)*h by positivity)
  have product := mul_le_mul size hr (Nat.cast_nonneg _) ((Nat.cast_nonneg z).trans size)
  push_cast
  nlinarith only [cost,mul_le_mul_of_nonneg_right product (show 0≤2*p by positivity)]

/-- At the paper's ceiling K, all inverse factors on the actual
logarithmic component band are eventually at most two, uniformly before
choosing the environment, varying second-atom probability, component
size and rank. -/
theorem printed_inverse_factors {d : ℕ → ℝ} {K₀ C qmin : ℝ} (kp : 0<K₀) (cn : 0≤C) (qp : 0<qmin)
    (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop,∀ q : ℝ,qmin≤q →
      let p := d n/n
      let K := ⌈K₀*n/(q*(d n)^4)⌉₊
      let D := C*(d n)^2*log n
      exp (4*(K:ℝ)*p*D)≤2 ∧ ∀ z h : ℕ,(z:ℝ)≤D → h≤2*K → (survivalFactor p z h)⁻¹≤2 := by
  have rates := GTAll.Quenched.deadline_mask_small_terms 1 pos lower upper
  have fees := (rates.1.const_mul (K₀/qmin)).add (rates.2 3 (by decide))
  simp only [pow_one,mul_zero,zero_add] at fees
  have small := fees.const_mul (4*C)
  rw [mul_zero] at small
  have edge := GTAll.Quenched.deadline_mask_small_terms 0 pos lower upper
  have rate : Tendsto (fun n : ℕ => d n/n) atTop (𝓝 0) := by
    simpa only [pow_zero,pow_one,mul_one] using edge.2 1 (by decide)
  have logs : 0<log 2 := log_pos (by norm_num)
  filter_upwards [small.eventually (gt_mem_nhds logs),rate.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    pos,eventually_gt_atTop (0:ℕ)] with n cheap half dp nz
  intro q ql p K D
  have np : 0<(n:ℝ) := by exact_mod_cast nz
  have n1 : 1≤(n:ℝ) := by exact_mod_cast nz
  have dn : 0≤D := mul_nonneg (mul_nonneg cn (sq_nonneg _)) (log_nonneg n1)
  have rp : 0<q := qp.trans_le ql
  have cost := (Nat.ceil_lt_add_one (show 0≤K₀*n/(q*(d n)^4) by positivity)).le
  have base : (K:ℝ)≤K₀*n/(qmin*(d n)^4)+1 := cost.trans (add_le_add_right
    (div_le_div_of_nonneg_left (mul_nonneg kp.le np.le) (mul_pos qp (pow_pos dp 4))
      (mul_le_mul_of_nonneg_right ql (pow_nonneg dp.le 4))) _)
  have expPay : exp (4*(K:ℝ)*p*D)≤2 := by
    rw [←exp_log (by norm_num : 0<(2:ℝ))]
    apply exp_le_exp.mpr
    have b := mul_le_mul_of_nonneg_right base (mul_nonneg (div_nonneg dp.le np.le) dn)
    have eq : 4*((K₀*n/(qmin*(d n)^4)+1)*(p*D))=
      (4*C)*((K₀/qmin)*(log n/d n)+(d n)^3*log n/n) := by
      dsimp only [p,D]; field_simp [np.ne',dp.ne',qp.ne']; ring
    change 4*(K:ℝ)*p*D≤log 2
    linarith only [b,eq,cheap]
  exact ⟨expPay,fun z h sz hpos => (inverse_survival_clock_bound (div_nonneg dp.le np.le) half.le sz hpos).trans expPay⟩
end GTAll.Energy
