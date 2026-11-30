import GTAll.PrescribedWindowOriginalMinimumLimit
import GTAll.PrescribedWindowSurvivalSign
import GTAll.PrescribedWindowRoundedBudgets
import GTAll.PrescribedWindowPhysicalSafetyRadius
import GTAll.PrescribedWindowPhysicalSandwich
import GTAll.PrescribedWindowOriginalSeedGaussian

namespace GTAll.Prescribed
open Filter Topology MeasureTheory Real Set GTAll.ERCenter GTAll.Clocks GTAll.ClockMargins GTAll.GaussianLimit
open scoped Classical

local instance stopLimitSeedSpace (n : ℕ) : MeasurableSpace (Finset (Fin n)) := ⊤
local instance stopLimitSeedDiscrete (n : ℕ) : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩

/-- Totalization for the zero-size initial indices of an asymptotic family. -/
noncomputable def passedPhysicalHorizon {n k : ℕ} {j : Fin n → ℕ}
    (idx : Fin (endCount k) ≃ (Σ i,Fin (j i))) (g : ℝ) : Set (ClockInput j) :=
  {z | if h : Nonempty (Fin (endCount k)) then g<@stopped n k h j idx z else False}

/-- Early survival at the prescribed Gaussian comparison budget, jointly over
the original seeds, marks and stub clocks. The coordinate may vary with n.
There is no lower bound on the speed of divergence of Λ. -/
theorem original_early_survival_limit (c C q₀ β : ℝ) (cp : 0<c)
    (qp : 0<q₀) (βp : 0<β) (βq : β<q₀) (β1 : β<1)
    (j : ∀ n,Fin n → ℕ) (d z : ℕ → ℝ) (a : ∀ n,Fin (n+1))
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
    ∀ (X : ℝ),(∀ᶠ n : ℕ in atTop,|(((a n).val:ℝ)-n*α n)/w n|≤X) →
    let x (n : ℕ) := (((a n).val:ℝ)-n*α n)/w n
    ∀ y : ℝ,Tendsto x atTop (𝓝 y) →
      Tendsto (fun n => (inputLaw (j n) (fun _ => ν n) (a n)
        (by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ (a n).isLt)).real
        (passedPhysicalHorizon (idx n) (clockTime (16*t n)))) atTop (𝓝 (standardCDF y)) := by
  intro g F B A α t w mx bp strong X coord x y xy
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
  have many : Tendsto (fun n : ℕ => (n:ℝ)*t n) atTop atTop := by
    apply ((tendsto_pow_atTop (by decide : 2≠0)).comp scale.1).congr'
    filter_upwards [tp] with n h
    exact sq_sqrt (mul_nonneg (Nat.cast_nonneg _) h.le)
  have ap : ∀ᶠ n in atTop,0<(a n).val := by
    filter_upwards [coord,center.eventually_gt_atTop X,scale.1.eventually_gt_atTop 0] with n h c wpos
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz,Nat.cast_zero,zero_sub,neg_div,abs_neg] at h
    exact (not_lt_of_ge ((le_abs_self _).trans h)) c
  have stub : ∀ᶠ n in atTop,Nonempty (Fin (endCount (k n))) := by
    filter_upwards [degrees,eventually_gt_atTop (0:ℕ)] with n h np
    let i : Fin n := ⟨0,np⟩
    exact ⟨(idx n).symm ⟨i,⟨0,h.1 i⟩⟩⟩
  let ha (n : ℕ) : (a n).val≤Fintype.card (Fin n) := by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ (a n).isLt
  let P n := inputLaw (j n) (fun _ => ν n) (a n).val (ha n)
  let u n := clockTime (16*t n)
  let σ n := d n*w n
  let lo n (s : ClockInput (j n)) := sInf ((fun v => ((endCount (k n):ℝ)*exp (-2*v)-observedInactive (j n) s v)/σ n) '' Icc 0 (u n))
  let noise n := originalOrdinaryHeight (j n) (ν n) (t n) (d n) (z n/t n)
  let radius n (s : ClockInput (j n)) := if h : Nonempty (Fin (endCount (k n))) then
    (@freeEndMaximum n (k n) h (j n) (idx n) (u n) s+1)/σ n else 0
  let Ev n := passedPhysicalHorizon (idx n) (u n)
  have early := (smallT.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/32))).mono (fun n h => show 16*t n≤1/2 by linarith)
  have nr := (early.and tp).mono fun n h => (clock_inverse (mul_nonneg (by norm_num : (0:ℝ)≤16) h.2.le) h.1 (by norm_num : (1/2:ℝ)<1)).1
  apply survival_from_scalar_limit P Ev lo noise radius x xy
  · filter_upwards [stub,ap,degrees,nr,dp,scale.1.eventually_gt_atTop 0] with n hs ha' deg un dn wn
    letI := hs
    filter_upwards [physical_gaussian_sandwich (j n) (idx n) (fun _ => ν n) (a n).val (ha n) ha' deg.1] with s sig
    simpa only [Ev,passedPhysicalHorizon,mem_setOf_eq,radius,dif_pos hs] using sig (u n) (σ n) un (mul_pos dn wn)
  · intro q
    have scalar := joint_original_gaussian_at_max c C q₀ β cp qp βp βq β1 j d z a ν dg degrees atoms mx bp strong X coord q
    apply scalar.congr'
    filter_upwards [mx,tp] with n maxim pos
    apply congrArg _
    ext s
    have id := ordinary_height_eq_field (j n) s.1.1 (ν n) maxim.1.1 (maxim.1.2.trans_lt β1) (σ:=σ n) (fun i => (s.2 i,s.1.2 i))
    change -q≤_ ↔ -q≤noise n s
    dsimp only [noise,originalOrdinaryHeight]; rw [div_mul_cancel₀ _ pos.ne']; rw [id]
  · intro e ep
    have minimum := original_window_minimum_limit c C q₀ β cp qp βp βq β1 j d z a ν dg k (.of_forall fun n => ⟨idx n⟩)
      degrees atoms mx bp strong X coord e ep
    have safety : Tendsto (fun n => (P n).real {s | e≤radius n s}) atTop (𝓝 0) := by
      apply tendsto_order.mpr
      constructor
      · intro v vn
        exact .of_forall fun _ => vn.trans_le measureReal_nonneg
      · intro v vp
        filter_upwards [physical_safety_radius_vanishes dg tp smallT many e ep v vp,stub,degrees,dp,eventually_gt_atTop (0:ℕ)] with n pr hs deg dn np
        letI := hs
        have ends := (prescribed_original_clock_drift np (j n) (idx n) dn deg.2.1 (ν n) (a n).val (le_refl (0:ℝ))).1
        simpa only [radius,dif_pos hs] using pr (k n) (j n) (idx n) ends (fun _ => ν n) (a n).val (ha n)
    simpa only [zero_add] using minimum.add safety

end GTAll.Prescribed
