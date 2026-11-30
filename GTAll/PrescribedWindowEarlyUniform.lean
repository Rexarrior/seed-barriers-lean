import GTAll.PrescribedWindowEarlySurvivalLimit
import GTAll.PrescribedCompactBudgetUniformity

namespace GTAll.Prescribed
open Filter Topology MeasureTheory Real Set GTAll.ERCenter GTAll.Clocks GTAll.ClockMargins GTAll.GaussianLimit
open scoped Classical
local instance compactSeedSpace (n : ℕ) : MeasurableSpace (Finset (Fin n)) := ⊤
local instance compactSeedDiscrete (n : ℕ) : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩

/-- Uniformity over the actual integer seed counts in every fixed Gaussian
band at the physical early horizon. All clocks and vertex marks are sampled
under the original pairing construction. -/
theorem original_early_survival_uniform (c C q₀ β : ℝ) (cp : 0<c)
    (qp : 0<q₀) (βp : 0<β) (βq : β<q₀) (β1 : β<1)
    (j : ∀ n,Fin n → ℕ) (d z : ℕ → ℝ)
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (dg : Tendsto d atTop atTop)
    (k : ℕ → ℕ) (idx : ∀ n,Fin (endCount (k n)) ≃ (Σ i,Fin (j n i)))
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
    let x (n : ℕ) (a : Fin (n+1)) := ((a.val:ℝ)-n*α n)/w n
    let survival (n : ℕ) (a : Fin (n+1)) := (inputLaw (j n) (fun _ => ν n) a.val
      (by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ a.isLt)).real
      (passedPhysicalHorizon (idx n) (clockTime (16*t n)))
    ∀ X : ℝ,∀ ε>0,∀ᶠ n in atTop,∀ a,|x n a|≤X → |survival n a-standardCDF (x n a)|<ε := by
  intro g F B A α t w mx bp strong x survival X
  obtain ⟨k₀,D,E,kp,Dp,Ep,all⟩ := true_prescribed_maximizer c C q₀ β qp βp βq β1
  have data : ∀ᶠ n : ℕ in atTop,
      0<B n ∧ k₀*(d n)^2≤A n ∧ B n≤D/d n ∧
      |z n/t n-1|≤E*(B n/d n) ∧ |α n/(B n^2/(2*A n))-1|≤E*(B n/d n) := by
    filter_upwards [dg.eventually all,degrees,atoms,mx,bp,eventually_gt_atTop (0:ℕ)] with n h jh a m pos nz
    obtain ⟨lo,_,hi,_,rate⟩ := h n nz (j n) jh.1 jh.2.1 jh.2.2 (ν n) a.1 a.2.1 a.2.2
    obtain ⟨r₁,r₂⟩ := rate (z n) m.1 m.2 pos
    exact ⟨pos,lo,(le_abs_self _).trans hi,r₁,r₂⟩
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
  have tp := (bp.and Apos).mono fun n h => div_pos h.1 h.2
  have center := gaussian_center_in_seed_units (C:=fun n : ℕ => n*α n) (w:=w) (Λ:=fun n : ℕ => n*(B n)^3/A n)
    (scale.1.eventually_gt_atTop 0) strong scale.2.2.2.1
  apply uniform_on_bounded_coordinates x survival standardCDF continuous_standardCDF _ _ X
  · intro y
    have sparse : Tendsto (fun n : ℕ => (n:ℝ)*α n/n) atTop (𝓝 0) := by
      apply scale.2.2.1.congr'
      filter_upwards [eventually_gt_atTop (0:ℕ)] with n npos
      have nz : (n:ℝ)≠0 := by exact_mod_cast npos.ne'
      field_simp [nz]
    let a (n : ℕ) : Fin (n+1) := ⟨min ⌊(n:ℝ)*α n+y*w n⌋₊ n,Nat.lt_succ_of_le (min_le_right ..)⟩
    have cuts := gaussian_rounded_budgets (fun n : ℕ => (n:ℝ)*α n) w scale.1 center sparse scale.2.1 y
    refine ⟨a,cuts.2.congr' ?_⟩
    filter_upwards [cuts.1] with n fits
    simp only [x,a,min_eq_left fits.2]
  · intro a y lim
    have near := Metric.tendsto_nhds.mp lim 1 zero_lt_one
    have bound : ∀ᶠ n in atTop,|x n (a n)|≤|y|+1 := by
      filter_upwards [near] with n h
      rw [Real.dist_eq] at h
      calc |x n (a n)| = |(x n (a n)-y)+y| := by rw [sub_add_cancel]
           _ ≤ |x n (a n)-y|+|y| := abs_add _ _
           _ ≤ |y|+1 := by linarith
    exact original_early_survival_limit c C q₀ β cp qp βp βq β1 j d z a ν dg k idx degrees atoms mx bp strong (|y|+1) bound y lim

end GTAll.Prescribed
