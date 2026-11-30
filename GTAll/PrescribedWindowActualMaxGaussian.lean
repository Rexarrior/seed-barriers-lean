import GTAll.PrescribedWindowOrdinaryGaussian
import GTAll.PrescribedWindowGaussianScales

namespace GTAll.Prescribed
open Filter Topology Real Set Finset MeasureTheory GTAll.ERCenter GTAll.Clocks GTAll.GaussianLimit

/-- The scalar Gaussian limit at the actual accessible maximizer, for every
bounded seed coordinate, conditional on any deterministic sequence of seed
identities. All auxiliary normalizations, sparse seed size, and vanishing
largest weights follow from the manuscript model and positive deficit. -/
theorem physical_ordinary_gaussian_at_max (c C q₀ β : ℝ) (cp : 0<c)
    (qp : 0<q₀) (βp : 0<β) (βq : β<q₀) (β1 : β<1)
    (j : ∀ n,Fin n → ℕ) (d z : ℕ → ℝ) (S : ∀ n,Finset (Fin n))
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
    (∀ (X : ℝ), (∀ᶠ n : ℕ in atTop,|((S n).card-n*α n)/w n|≤X) →
    ∀ x : ℝ,Tendsto (fun n => ((Measure.pi (fun i => clockRowLaw (j n i) (ν n))).map
      (ordinaryRankHeight (j n) (S n) ((ν n).real {1}) (z n) (d n*w n))).real (Ici (-x)))
      atTop (𝓝 (standardCDF x))) := by
  intro g F B A α t w mx bp strong X coord x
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
  have ranks := gaussian_rank_scale_limits kp Dp Ep dg (data.mono fun n h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩)
  apply physical_ordinary_gaussian c C cp j d t z S ν dg scale.1
    (degrees.mono fun _ h => h.2.1) (degrees.mono fun _ h => h.2.2) (atoms.mono fun _ h => h.2.1)
    _ ranks.1 ranks.2 (scale.2.2.2.2 (fun n => (S n).card) X coord) x
  filter_upwards [bp,Apos,mx] with n bn an m
  exact ⟨div_pos bn an,m.1.1,m.1.2.trans_lt β1⟩

end GTAll.Prescribed
