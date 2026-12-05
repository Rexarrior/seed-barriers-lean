import GTAll.OriginalGainStationaryMargin
import GTAll.DeadlineUniformGrowth

namespace GTAll.Service
open Filter Topology Real GTAll.Quenched

/-- Pay the slope displacement, the entire exponential higher-threshold
remainder and the service numerator uniformly in the printed window.
The common index precedes the physical cap, slope and environment. -/
theorem original_gain_scale_payments {d : ℕ → ℝ} {W lo hi T K₀ : ℝ}
    (Wp : 0<W) (lp : 0<lo) (hiP : 0<hi) (Tn : 0≤T) (Kp : 0<K₀)
    (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop,∀ b K : ℕ,∀ slope s : ℝ,
      let p := d n/n
      let ε := 1/(log n)^2
      (b:ℝ)≤W*n/(d n)^3 → K₀*n/(d n)^4≤K →
      lo*d n≤slope → slope≤s → s≤hi*d n → s-slope≤T →
      s-slope≤ε*slope ∧ s*((n:ℝ)*p*((b:ℝ)*p)^2*exp (b*p)/2)≤ε ∧
      (b:ℝ)≤(W/(K₀*lo))*s*K := by
  let C := hi*W^2*exp W
  have Cp : 0<C := by dsimp only [C]; positivity
  have grow := deadline_uniform_growth (1+T/lo+C) (by positivity) pos lower upper
  filter_upwards [grow,eventually_gt_atTop (0:ℕ)] with n gr nn
  obtain ⟨d2,_,l2,_,_,large,_,_,_⟩ := gr
  have np : 0<(n:ℝ) := by exact_mod_cast nn
  have d1 : 1≤d n := by linarith only [d2]
  have dp : 0<d n := zero_lt_one.trans_le d1
  have logp : 0<log n := by linarith only [l2]
  have lpow := sq_pos_of_pos logp
  intro b K slope s p ε bcap kfloor slo ss shi st
  have sp := (mul_pos lp dp).le.trans slo
  have td : (T/lo)*(log n)^2≤d n :=
    (mul_le_mul_of_nonneg_right (by linarith only [Cp] : T/lo≤1+T/lo+C) lpow.le).trans large
  have sl : T*(log n)^2≤slope := by
    have h := mul_le_mul_of_nonneg_left td lp.le
    calc T*(log n)^2 = lo*((T/lo)*(log n)^2) := by field_simp
         _ ≤ slope := h.trans slo
  have small : C*(log n)^2≤(d n)^2 := by
    have bound : C≤1+T/lo+C := by linarith only [div_nonneg Tn lp.le]
    exact ((mul_le_mul_of_nonneg_right bound lpow.le).trans large).trans (by nlinarith only [mul_nonneg dp.le (sub_nonneg.mpr d1)])
  have pn : 0≤p := (div_pos dp np).le
  have bp : (b:ℝ)*p≤W/(d n)^2 := by
    apply (mul_le_mul_of_nonneg_right bcap pn).trans_eq
    dsimp only [p]; field_simp [np.ne',dp.ne']; ring
  have wbd : W/(d n)^2≤W := div_le_self Wp.le (one_le_pow₀ d1)
  have expbd := exp_le_exp.mpr (bp.trans wbd)
  have powbd := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg b) pn) bp 2
  have nd : (n:ℝ)*p=d n := by dsimp only [p]; field_simp
  refine ⟨?_,?_,?_⟩
  · rw [show ε*slope=slope/(log n)^2 by dsimp only [ε]; ring]
    exact st.trans ((le_div_iff₀ lpow).mpr sl)
  · rw [nd]
    have prod := mul_le_mul powbd expbd (exp_pos _).le (sq_nonneg _)
    calc
      _ = (s*d n/2)*(((b:ℝ)*p)^2*exp (b*p)) := by ring
      _ ≤ ((hi*d n)*d n/2)*((W/(d n)^2)^2*exp W) :=
        mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right shi dp.le) (by norm_num)) prod
          (mul_nonneg (sq_nonneg _) (exp_pos _).le) (by positivity)
      _ = C/(d n)^2/2 := by dsimp only [C]; field_simp [dp.ne']; ring
      _ ≤ C/(d n)^2 := by linarith only [div_nonneg Cp.le (sq_nonneg (d n))]
      _ ≤ ε := (div_le_div_iff₀ (sq_pos_of_pos dp) lpow).mpr (by simpa only [one_mul] using small)
  · have coeff : 0≤W/(K₀*lo) := by positivity
    calc (b:ℝ) ≤ W*n/(d n)^3 := bcap
         _ = (W/(K₀*lo))*(lo*d n)*(K₀*n/(d n)^4) := by field_simp [dp.ne',lp.ne',Kp.ne']; ring
         _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (slo.trans ss) coeff)
           kfloor (by positivity) (mul_nonneg coeff (sp.trans ss))
end GTAll.Service
