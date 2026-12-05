import GTAll.WindowPrintedStrip

namespace GTAll.ERCenter
open MeasureTheory Filter Topology Real GTAll.Marks GTAll.HitTimes

/-- Global and local noise budgets from the manuscript, at every real
ℓ>0. Normalizing by the printed thresholds gives probability at most a
constant divided by ℓ in both inequalities. -/
theorem physical_logarithmic_noise_prices (c q₀ L : ℝ) (cp : 0<c) (qp : 0<q₀) (large : 1+16*c/q₀<L) :
    ∀ᶠ d : ℝ in atTop,∀ (n : ℕ),d^5≤n →
    ∀ (ν : Measure ℕ) (μ : Measure Bool) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ],
    ν.real {0}=0 → ν.real {1}=(1-c/d)/d → q₀≤ν.real {2} → μ.real {true}=d/n →
    ∀ (S : Finset (Fin n)) (k : ℕ),k≤cutoff L n d → ∀ ℓ R : ℝ,0<ℓ → 0≤R → R≤L*n/d^3 →
    let P := (Measure.pi (fun _ : Fin n => ν)).prod (innovationLaw n (Fin n) μ)
    let w := sqrt (n/(ν.real {2}*d^3))
    P.real {z | ∃ t≤cutoff L n d,w*sqrt ℓ+ℓ< |centeredCount S ν μ t z|}≤16*(1+4*L)*L/ℓ ∧
    P.real {z | ∃ t : ℕ, |(t:ℝ)-k|≤R ∧ sqrt (R*ℓ)+ℓ< |centeredCount S ν μ t z-centeredCount S ν μ k z|}≤128*(1+8*L)/ℓ := by
  have lp : 0<L := by linarith only [large,div_pos (mul_pos (by norm_num : (0:ℝ)<16) cp) qp]
  filter_upwards [original_early_noise_price c q₀ L cp qp large,original_unclipped_strip_price c q₀ L cp qp large,
    eventually_gt_atTop (0:ℝ)] with d global local' dp
  intro n n5 ν μ _ _ zero first two rate S k hk ℓ R lg rn cap P w
  have np := (pow_pos dp 5).trans_le n5
  have qpos := qp.trans_le two
  have wp : 0<w := sqrt_pos.mpr (div_pos np (mul_pos qpos (pow_pos dp _)))
  have ws : w^2=(n:ℝ)/(ν.real {2}*d^3) := sq_sqrt (div_nonneg np.le (mul_nonneg qpos.le (pow_nonneg dp.le _)))
  have g := global n n5 ν μ zero first two rate S (w*sqrt ℓ+ℓ) (by positivity)
  have l := local' n n5 ν μ zero first two rate S k hk R (sqrt (R*ℓ)+ℓ) rn cap (by positivity)
  have hs : (cutoff L n d:ℝ)≤L*w^2 := by
    have q1 : ν.real {2}≤1 := measureReal_le_one
    have raw : (n:ℝ)/d^3≤w^2 := by
      rw [ws]; apply div_le_div_of_nonneg_left np.le (mul_pos qpos (pow_pos dp 3))
      exact mul_le_of_le_one_left (pow_nonneg dp.le 3) q1
    have flo := Nat.floor_le (div_nonneg (mul_nonneg lp.le np.le) (pow_nonneg dp.le 3))
    exact flo.trans ((show L*n/d^3=L*(n/d^3) by ring).le.trans (mul_le_mul_of_nonneg_left raw lp.le))
  constructor
  · apply g.trans
    apply (div_le_div_iff₀ (by positivity) lg).mpr
    have sq := pow_le_pow_left₀ (show 0≤w*sqrt ℓ by positivity) (le_add_of_nonneg_right lg.le) 2
    rw [mul_pow,sq_sqrt lg.le] at sq
    have room := (mul_le_mul_of_nonneg_right hs lg.le).trans (by
      calc (L*w^2)*ℓ = L*(w^2*ℓ) := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_left sq lp.le)
    nlinarith only [mul_le_mul_of_nonneg_left room (show 0≤16*(1+4*L) by positivity)]
  · apply l.trans
    apply (div_le_div_iff₀ (by positivity) lg).mpr
    have sq := pow_le_pow_left₀ (sqrt_nonneg (R*ℓ)) (le_add_of_nonneg_right lg.le) 2
    rw [sq_sqrt (mul_nonneg rn lg.le)] at sq
    nlinarith only [mul_le_mul_of_nonneg_left sq (show 0≤128*(1+8*L) by positivity)]

end GTAll.ERCenter
