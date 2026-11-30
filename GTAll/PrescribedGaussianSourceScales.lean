import GTAll.PrescribedWindowEarlyUniform
namespace GTAll.Prescribed
open Filter Topology Real Set MeasureTheory GTAll.ERCenter GTAll.ClockMargins GTAll.Clocks GTAll.GaussianLimit

/-- The original graph coefficients supply the analytic scale inputs, the
positive central budget, and rounded budgets at every fixed Gaussian cut. -/
theorem physical_gaussian_source_scales (c C q₀ β : ℝ)
    (qp : 0<q₀) (βp : 0<β) (βq : β<q₀) (β1 : β<1)
    (j : ∀ n,Fin n → ℕ) (d z : ℕ → ℝ)
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (dg : Tendsto d atTop atTop)
    (degrees : ∀ᶠ n in atTop,(∀ i,0<j n i) ∧ mean (fun i => (j n i:ℝ))=d n ∧
      ∀ i,|(j n i:ℝ)-d n|≤C*sqrt (d n))
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n ∧ q₀≤(ν n).real {2}) :
    let g n := thresholdCDF (ν n)
    let F n := response (j n) (d n) (g n)
    let B n := b (j n) (d n) (g n)
    let A n := K (j n) (d n) (g n)
    let α n := GTAll.barrier (F n) (z n)
    let t n := B n/A n
    let w (n : ℕ) := sqrt (n*t n)
    (∀ᶠ n in atTop,z n∈Icc 0 β ∧ ∀ y∈Icc 0 β,GTAll.barrier (F n) y≤α n) →
    (∀ᶠ n in atTop,0<B n) → Tendsto (fun n : ℕ => n*(B n)^3/A n) atTop atTop →
    (∃ lo>0,∀ᶠ n in atTop,lo*(d n)^2≤A n ∧ A n≤4*(d n)^2) ∧ Tendsto B atTop (𝓝 0) ∧
    (∀ᶠ n in atTop,B n^2/(4*A n)≤α n ∧ α n≤B n^2/A n) ∧ Tendsto w atTop atTop ∧
    ∀ x : ℝ,Tendsto (fun n : ℕ => ((min ⌊n*α n+x*w n⌋₊ n:ℕ)-n*α n)/w n) atTop (𝓝 x) := by
  intro g F B A α t w mx bp strong
  obtain ⟨k₀,D,E,kp,Dp,Ep,all⟩ := true_prescribed_maximizer c C q₀ β qp βp βq β1
  have dataset : ∀ᶠ n : ℕ in atTop,
      0<B n ∧ k₀*(d n)^2≤A n ∧ B n≤D/d n ∧
      |z n/t n-1|≤E*(B n/d n) ∧ |α n/(B n^2/(2*A n))-1|≤E*(B n/d n) ∧ A n≤4*(d n)^2 := by
    filter_upwards [dg.eventually all,degrees,atoms,mx,bp,eventually_gt_atTop (0:ℕ)] with n h jh a m pos nz
    obtain ⟨lo,upper,hi,_,rate⟩ := h n nz (j n) jh.1 jh.2.1 jh.2.2 (ν n) a.1 a.2.1 a.2.2
    obtain ⟨r₁,r₂⟩ := rate (z n) m.1 m.2 pos
    exact ⟨pos,lo,(le_abs_self _).trans hi,r₁,r₂,upper⟩
  have data := dataset.mono (fun n p => show 0<B n ∧ k₀*(d n)^2≤A n ∧ B n≤D/d n ∧
    |z n/t n-1|≤E*(B n/d n) ∧ |α n/(B n^2/(2*A n))-1|≤E*(B n/d n) from
    ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2.1⟩)
  have dp := dg.eventually_gt_atTop 0
  have Apos := (data.and dp).mono (fun n h => (mul_pos kp (sq_pos_of_pos h.2)).trans_le h.1.2.1)
  have inv := (tendsto_inv_atTop_zero (𝕜:=ℝ)).comp dg
  have cap := inv.const_mul D
  rw [mul_zero] at cap
  have smallB : Tendsto B atTop (𝓝 0) := squeeze_zero' (bp.mono fun _ h => h.le)
    (data.mono fun n h => h.2.2.1.trans_eq (by dsimp only [Function.comp_apply]; ring)) cap
  have Aone : ∀ᶠ n in atTop,1≤A n := by
    filter_upwards [data,dg.eventually_ge_atTop (max 1 k₀⁻¹)] with n h large
    have d1 := (le_max_left _ _).trans large
    have di := (le_max_right _ _).trans large
    have m := (mul_le_mul_of_nonneg_left di kp.le)
    rw [mul_inv_cancel₀ kp.ne'] at m
    exact m.trans ((mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (d n-1),d1] : d n≤d n^2) kp.le).trans h.2.1)
  have smallT : Tendsto t atTop (𝓝 0) := squeeze_zero'
    ((bp.and Apos).mono fun _ h => div_nonneg h.1.le h.2.le)
    ((bp.and Aone).mono fun _ h => div_le_self h.1.le h.2) smallB
  have smallErr := (smallB.mul inv).const_mul E
  rw [zero_mul,mul_zero] at smallErr
  have alphaRatio : Tendsto (fun n => α n/(B n^2/(2*A n))) atTop (𝓝 1) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simp only [Real.dist_eq]
    apply squeeze_zero' (.of_forall fun _ => abs_nonneg _) _ smallErr
    filter_upwards [data] with n h
    exact h.2.2.2.2.trans_eq (by dsimp only [Function.comp_apply]; ring)
  have scale := prescribed_gaussian_width (bp.and Apos) smallB smallT alphaRatio strong
  have center := gaussian_center_in_seed_units (C:=fun n : ℕ => n*α n) (w:=w) (Λ:=fun n : ℕ => n*(B n)^3/A n)
    (scale.1.eventually_gt_atTop 0) strong scale.2.2.2.1
  have rough : ∀ᶠ n in atTop,B n^2/(4*A n)≤α n ∧ α n≤B n^2/A n := by
    have close := Metric.tendsto_nhds.mp alphaRatio (1/2) (by norm_num)
    filter_upwards [close,bp,Apos] with n near bpos kpos
    rw [Real.dist_eq] at near
    have mid : 0<B n^2/(2*A n) := by positivity
    have lo : (1/2:ℝ)≤α n/(B n^2/(2*A n)) := by linarith only [(abs_lt.mp near).1]
    have hi : α n/(B n^2/(2*A n))≤2 := by linarith only [(abs_lt.mp near).2]
    exact ⟨(show B n^2/(4*A n)=(1/2)*(B n^2/(2*A n)) by ring).trans_le ((le_div_iff₀ mid).mp lo),
      ((div_le_iff₀ mid).mp hi).trans_eq (by ring)⟩
  refine ⟨⟨k₀,kp,dataset.mono (fun _ p => ⟨p.2.1,p.2.2.2.2.2⟩)⟩,smallB,rough,scale.1,?_⟩
  intro x
  have shrink : Tendsto (fun n : ℕ => (n:ℝ)*α n/n) atTop (𝓝 0) := by
    apply scale.2.2.1.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n npos
    have nz : (n:ℝ)≠0 := by exact_mod_cast npos.ne'
    field_simp [nz]
  have cuts := gaussian_rounded_budgets (fun n : ℕ => (n:ℝ)*α n) w scale.1 center shrink scale.2.1 x
  apply cuts.2.congr'
  filter_upwards [cuts.1] with n fits
  simp only [min_eq_left fits.2]
end GTAll.Prescribed
