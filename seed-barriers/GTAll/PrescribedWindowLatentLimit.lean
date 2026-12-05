import GTAll.PrescribedWindowLatentError
import GTAll.PrescribedWindowActualMaxGaussian

namespace GTAll.Prescribed
open Filter Topology MeasureTheory Real Set GTAll.ERCenter GTAll.Clocks GTAll.ClockMargins

local instance latentLimitSpace (n : ℕ) : MeasurableSpace (Finset (Fin n)) := ⊤
local instance latentLimitDiscrete (n : ℕ) : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩

/-- The true centered inactive height differs uniformly from the leading field by
o_P(σ) on the full physical interval for every prescribed Gaussian-window family. -/
theorem prescribed_original_latent_approximation (c C q₀ β : ℝ)
    (qp : 0<q₀) (βp : 0<β) (βq : β<q₀) (β1 : β<1)
    (j : ∀ n,Fin n → ℕ) (d z : ℕ → ℝ) (a : ∀ n,Fin (n+1))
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
    ∀ (X : ℝ),(∀ᶠ n : ℕ in atTop,|(((a n).val:ℝ)-n*α n)/w n|≤X) → ∀ e>0,
      Tendsto (fun n => (inputLaw (j n) (fun _ => ν n) (a n)
        (by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ (a n).isLt)).real
        {s | ∃ u∈Icc 0 (clockTime (16*t n)),e≤|(meanProfile (j n) (fun _ => ν n) (a n) u-
         observedInactive (j n) s u)/(d n*w n)-
         ordinaryField (j n) s.1.1 (ν n) u (fun i => (s.2 i,s.1.2 i))/(d n*w n)|}) atTop (𝓝 0) := by
  intro g F B A α t w mx bp strong X coord e ep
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
  let C' := max C 0
  have cc : 0≤C' := le_max_right _ _
  have width : ∀ᶠ n in atTop,∀ i,|(j n i:ℝ)-d n|≤C'*sqrt (d n) :=
    degrees.mono (fun n h i => (h.2.2 i).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sqrt_nonneg _)))
  have caps : ∀ᶠ n in atTop,∀ i,(j n i:ℝ)≤2*d n := by
    filter_upwards [width,dp,dg.eventually_ge_atTop (C'^2)] with n h pos big
    have bound := sqrt_le_sqrt big
    rw [sqrt_sq cc] at bound
    have r := mul_le_mul_of_nonneg_right bound (sqrt_nonneg (d n))
    rw [mul_self_sqrt pos.le] at r
    intro i; linarith only [(abs_le.mp (h i)).2,r]
  have tp := (bp.and Apos).mono fun n h => div_pos h.1 h.2
  have early : ∀ᶠ n in atTop,16*t n≤1/2 := (smallT.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/32))).mono fun _ h => by linarith
  have rn := (tp.and early).mono fun n h => (clock_inverse (mul_nonneg (by norm_num : (0:ℝ)≤16) h.1.le) h.2 (by norm_num : (1/2:ℝ)<1)).1
  have tight : Tendsto (fun n => (d n)^2*t n) atTop (𝓝 0) := by
    apply squeeze_zero' ((dp.and tp).mono fun n h => mul_nonneg (sq_nonneg _) h.2.le) _ (by simpa only [zero_div] using smallB.div_const k₀)
    filter_upwards [data,Apos] with n h pos
    change (d n)^2*(B n/A n)≤B n/k₀
    rw [le_div_iff₀ kp]
    calc (d n)^2*(B n/A n)*k₀=(k₀*(d n)^2)*(B n/A n) := by ring
         _ ≤ A n*(B n/A n) := mul_le_mul_of_nonneg_right h.2.1 (div_nonneg h.1.le pos.le)
         _ = B n := by field_simp
  have ha (n : ℕ) : (a n).val≤Fintype.card (Fin n) := by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ (a n).isLt
  have seed := gaussian_seed_maximum_vanishes (b:=B) (t:=t) (α:=α) cc dg j width caps ν (fun n => (a n).val) ha
    (fun n => clockTime (16*t n)) rn X ((data.and tp).mono fun _ h => ⟨h.1.1,h.2,h.1.2.2.1⟩)
    (strong.congr' (.of_forall fun n => by dsimp only [t]; ring))
    (alphaRatio.congr' (.of_forall fun n => by dsimp only [t]; ring)) coord
  have tail := (((inv.add (tight.const_mul 32)).const_mul 32768).div_const ((e/2)^2)).add (seed.div_const ((e/2)^2))
  simp only [mul_zero,add_zero,zero_div] at tail
  apply squeeze_zero' (.of_forall fun _ => measureReal_nonneg) _ tail
  filter_upwards [dp,tp,early,caps,atoms,eventually_gt_atTop (0:ℕ)] with n pos tn et cap atom np
  have pay := original_latent_error_probability (j n) (ν n) atom.1 (a n).val (ha n) np pos cap tn et ep
  apply pay.trans_eq
  have ws : (w n)^2=(n:ℝ)*t n := sq_sqrt (mul_nonneg (Nat.cast_nonneg _) tn.le)
  change _=32768*((d n)⁻¹+32*((d n)^2*t n))/(e/2)^2+
    gaussianSeedMaximumMoment (j n) (ν n) (a n) (ha n) (clockTime (16*t n))/(n*(d n)^2*t n)/(e/2)^2
  change 32768*((d n)⁻¹+32*(d n)^2*t n)/(e/2)^2+
    gaussianSeedMaximumMoment (j n) (ν n) (a n) (ha n) (clockTime (16*t n))/(e/2*(d n*w n))^2=_
  rw [mul_pow,mul_pow,ws]; ring

end GTAll.Prescribed
