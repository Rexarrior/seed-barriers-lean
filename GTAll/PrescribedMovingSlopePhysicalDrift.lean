import GTAll.PrescribedMovingSlopeQuadraticError
import GTAll.PrescribedWindowPhysicalPenalty
namespace GTAll.Prescribed
open Set Filter Topology Real MeasureTheory GTAll.Clocks GTAll.ClockMargins GTAll.Rows GTAll.ERCenter

/-- Uniform compact drift estimate at the original moving seed coordinate
and signed slope. Both coordinates need only be bounded. -/
theorem physical_drift_at_actual_moving_slope (c C q : ℝ) (qp : 0<q)
    (j : ∀ n,Fin n → ℕ) (d : ℕ → ℝ) (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)]
    (k : ℕ → ℕ) (idx : ∀ n,Fin (endCount (k n)) ≃ (Σ i,Fin (j n i)))
    (dg : Tendsto d atTop atTop) (growth : Tendsto (fun n : ℕ => d n^4/n) atTop (𝓝 0))
    (degrees : ∀ᶠ n in atTop,(∀ i,0<j n i) ∧ mean (fun i => (j n i:ℝ))=d n ∧
      ∀ i,|(j n i:ℝ)-d n|≤C*sqrt (d n))
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n ∧ q≤(ν n).real {2})
    (a : ℕ → ℕ) (R X H : ℝ) :
    let g n := thresholdCDF (ν n)
    let A n := K (j n) (d n) (g n)
    let D n := b (j n) (d n) (g n)
    let U (n : ℕ) := brownianSeedUnit n (A n)
    let u (n : ℕ) := brownianClockUnit n (A n)
    (∀ᶠ n in atTop,|(a n:ℝ)/U n|≤X ∧ |D n*U n|≤H) →
    ∀ ε>0,∀ᶠ n in atTop,∀ s∈Icc 0 R,|testDrift (k:=k n) (j n) (fun _ => ν n) (a n) (s*u n)/(d n*U n)-
      ((a n:ℝ)/U n-(D n*U n)*s+s^2/2)|<ε := by
  intro g A D U u bound ε ep
  let F n := response (j n) (d n) (g n)
  let M n := 64*(d n)^3
  let q₀ := q/32
  have q₀p : 0<q₀ := by dsimp only [q₀]; positivity
  have inv := (tendsto_inv_atTop_zero (𝕜:=ℝ)).comp dg
  have mass : Tendsto (fun n => (1-c/d n)/d n) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x:=(1:ℝ)) |>.sub (inv.const_mul c)).mul inv
  have data : ∀ᶠ n in atTop,0<d n ∧ q₀*d n^2≤A n ∧ A n≤4*d n^2 ∧
      F n 0=0 ∧ deriv (F n) 0=1-D n ∧ iteratedDeriv 2 (F n) 0=A n ∧
      ∀ z∈Icc 0 1,|iteratedDeriv 3 (F n) z|≤M n := by
    filter_upwards [degrees,atoms,dg.eventually_ge_atTop 16,dg.eventually_ge_atTop ((2*C)^2),
      mass.eventually_lt_const (show 0<q/2 by positivity),eventually_gt_atTop (0:ℕ)] with n deg atom hd sq half nz
    letI : Nonempty (Fin n) := ⟨⟨0,nz⟩⟩
    have dp : 0<d n := by linarith only [hd]
    have cut := sqrt_le_sqrt sq
    rw [sqrt_sq_eq_abs] at cut
    have prod := mul_le_mul_of_nonneg_right ((le_abs_self (2*C)).trans cut) (sqrt_nonneg (d n))
    have reg : C*sqrt (d n)≤d n/2 := by nlinarith only [prod,sq_sqrt dp.le]
    have law := (threshold_law_of_atoms (ν n) atom.1 atom.2.1 atom.2.2).1
    have model : ListData c C q (d n) (j n) (g n) := ⟨deg.1,deg.2.1,deg.2.2,law.zero,law.support,
      (fun _ _ h => measureReal_mono (Iic_subset_Iic.mpr h)),law.first,law.second⟩
    obtain ⟨lo,hi,_,third⟩ := coefficient_bounds model qp hd reg half.le
    have jets := response_jets model
    exact ⟨dp,by dsimp only [q₀]; linarith only [lo],hi,
      (probability_properties dp deg.2.1 deg.1 model.zero model.bounded model.monotone).1,
      by simpa only [iteratedDeriv_one] using jets.1,jets.2,third⟩
  have scales := brownian_scales q₀p dg growth (data.mono (fun _ h => ⟨h.2.1,h.2.2.1⟩))
  have rem : Tendsto (fun n => M n/A n*u n) atTop (𝓝 0) := by
    have bounds : ∀ᶠ n in atTop,0≤M n/A n*u n ∧ M n/A n*u n≤(64/q₀)*(d n*u n) := by
      filter_upwards [data,eventually_gt_atTop (0:ℕ)] with n h nz
      have low := mul_pos q₀p (sq_pos_of_pos h.1)
      have kp := low.trans_le h.2.1
      have up := (brownian_units (show 0<(n:ℝ) by exact_mod_cast nz) kp).2.1
      have cut : M n/A n≤(64/q₀)*d n := by
        apply (div_le_div_of_nonneg_left (show 0≤M n by dsimp only [M]; exact mul_nonneg (by norm_num) (pow_nonneg h.1.le _)) low h.2.1).trans_eq
        dsimp only [M]; field_simp [q₀p.ne',h.1.ne']; ring
      exact ⟨mul_nonneg (div_nonneg (by dsimp only [M]; exact mul_nonneg (by norm_num) (pow_nonneg h.1.le _)) kp.le) up.le,
        (mul_le_mul_of_nonneg_right cut up.le).trans_eq (by ring)⟩
    apply squeeze_zero' (bounds.mono (fun _ h => h.1)) (bounds.mono (fun _ h => h.2))
    simpa only [mul_zero] using scales.2.2.2.const_mul (64/q₀)
  have jets := data.mono (fun n h => And.intro h.1 (And.intro ((mul_pos q₀p (sq_pos_of_pos h.1)).trans_le h.2.1)
    (And.intro (show 0≤M n by dsimp only [M]; exact mul_nonneg (by norm_num) (pow_nonneg h.1.le _)) (And.intro (response_smooth (j n) (d n) (g n) 3) h.2.2.2))))
  let T := H*R+R^2/2+1
  let e (n : ℕ) := M n/A n*u n*R^3/2
  let δ (n : ℕ) := R*u n+U n/n*T
  have ez : Tendsto e atTop (𝓝 0) := by simpa only [e,zero_mul,zero_div] using (rem.mul_const (R^3)).div_const 2
  have dz : Tendsto δ atTop (𝓝 0) := by
    simpa only [δ,mul_zero,zero_mul,add_zero] using (scales.2.2.1.const_mul R).add (scales.2.1.mul_const T)
  have lim := ((ez.add ((scales.2.2.1.mul_const (R^2)).const_mul (H+R))).add (dz.const_mul X)).add
    ((scales.2.2.1.const_mul R).mul_const (2*X+T))
  simp only [mul_zero,zero_mul,add_zero] at lim
  filter_upwards [jets,ez.eventually (gt_mem_nhds zero_lt_one),dz.eventually (gt_mem_nhds zero_lt_one),
    lim.eventually (gt_mem_nhds ep),bound,degrees,eventually_gt_atTop (0:ℕ)] with n jts es ds tiny cap deg nz
  intro s within
  obtain ⟨dp,kp,mp,sm,zero,one,two,three⟩ := jts
  have np : 0<(n:ℝ) := by exact_mod_cast nz
  have units := brownian_units np kp
  have eq := (prescribed_original_clock_drift nz (j n) (idx n) dp deg.2.1 (ν n) (a n) (mul_nonneg within.1 units.2.1.le)).2
  rw [eq]
  exact (moving_slope_quadratic_error np dp kp mp (F n) sm zero one two three within cap.2 cap.1 es.le ds.le).trans_lt tiny
end GTAll.Prescribed
