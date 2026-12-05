import GTAll.ReferenceEnvironmentData
import GTAll.DeadlineMaskRates

namespace GTAll.Quenched
open Real MeasureTheory Filter Topology Finset

/-- Both positive label atoms can be controlled even at relative width
1/(d log³ n). This statement permits the law of the other thresholds
and the outer edge field to vary with n. -/
theorem refined_original_atom {d : ℕ → ℝ} {b : ℝ} (bp : 0<b)
    (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0))
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (μ : ℕ → Measure Bool) [∀ n,IsProbabilityMeasure (μ n)]
    (a : ℕ) (mass : ∀ᶠ n in atTop,b/d n≤(ν n).real {a}) :
    ∀ᶠ e : EnvironmentPoint in environmentFilter (referenceEnvironmentLaw ν μ),
      |empiricalAtom a e/(e.1*(ν e.1).real {a})-1|≤1/(d e.1*(log e.1)^3) := by
  let ℓ (n : ℕ) := log (n:ℝ)
  let δ n := 1/(d n*(ℓ n)^3)
  let inverseScale n := ((d n)^3*(ℓ n)^6/n)/(b/4)
  have tiny := ((deadline_mask_small_terms 6 pos lower upper).2 3 (by decide)).div_const (b/4)
  rw [zero_div] at tiny
  have ns : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have lg : Tendsto ℓ atTop atTop := tendsto_log_atTop.comp ns
  have good := (ns.eventually_gt_atTop 0).and (((component_window_rates pos lower upper).1.eventually_ge_atTop 1).and (lg.eventually_ge_atTop 1))
  have ip : ∀ᶠ n in atTop, 0 < inverseScale n := by
    filter_upwards [good] with n ⟨np,d1,l1⟩
    have dp := zero_lt_one.trans_le d1
    have lp := zero_lt_one.trans_le l1
    dsimp only [inverseScale]; positivity
  have grow := (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨(show Tendsto inverseScale atTop (𝓝 0) from tiny),ip⟩))
  have price := (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp grow)).const_mul 2
  rw [mul_zero] at price
  change Tendsto (fun n => (referenceEnvironmentLaw ν μ n).real {z | ¬|empiricalAtom a ⟨n,z⟩/(n*(ν n).real {a})-1|≤δ n}) atTop (𝓝 0)
  apply squeeze_zero' (.of_forall fun _ => measureReal_nonneg) _ price
  filter_upwards [good,mass] with n ⟨np,d1,l1⟩ prob
  have nz : 0<n := by exact_mod_cast np
  have dp := zero_lt_one.trans_le d1
  have lp := zero_lt_one.trans_le l1
  have rp := (div_pos bp dp).trans_le prob
  have upperδ : δ n≤1 := (div_le_one (mul_pos dp (pow_pos lp 3))).mpr (one_le_mul_of_one_le_of_one_le d1 (one_le_pow₀ l1))
  have delta : 0<δ n := by dsimp only [δ]; positivity
  have pa := original_atom_relative_tail n n a nz (ν n) (μ n) delta rp
  have cost : (inverseScale n)⁻¹≤(δ n)^2/(2*(1+δ n/3))*(n*(ν n).real {a}) := by
    have den : 2*(1+δ n/3)≤4 := by linarith only [upperδ]
    have first := div_le_div_of_nonneg_left (sq_nonneg (δ n)) (by positivity : 0<2*(1+δ n/3)) den
    have both := mul_le_mul first (mul_le_mul_of_nonneg_left prob np.le)
      (mul_nonneg np.le (div_pos bp dp).le) (by positivity)
    refine Eq.trans_le ?_ both
    dsimp only [inverseScale,δ]; field_simp [np.ne',bp.ne',dp.ne',lp.ne']; ring
  refine le_trans ?_ (pa.trans ?_)
  · apply measureReal_mono
    intro z h
    exact (lt_of_not_ge h).le
    exact measure_ne_top (referenceEnvironmentLaw ν μ n) _
  · apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ)≤2)
    apply exp_le_exp.mpr
    simpa only [neg_mul,Function.comp_apply] using neg_le_neg cost
end GTAll.Quenched
