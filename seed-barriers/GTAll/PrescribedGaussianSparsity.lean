import GTAll.PrescribedWindowMaximizer

namespace GTAll.Prescribed
open Filter Topology Real MeasureTheory GTAll.ERCenter

/-- In the Gaussian regime the original degree list implies d⁵/n → 0,
hence also the d⁴/n hypothesis of the intermediate-clock transfer and the
late simplicity payment. No extra growth condition is imposed on d. -/
theorem original_gaussian_degree_sparsity (c C q β : ℝ) (qp : 0<q) (βp : 0<β) (βq : β<q) (β1 : β<1)
    (j : ∀ n,Fin n → ℕ) (d : ℕ → ℝ) (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)]
    (dg : Tendsto d atTop atTop)
    (degrees : ∀ᶠ n in atTop,(∀ i,0<j n i) ∧ mean (fun i => (j n i:ℝ))=d n ∧
      ∀ i,|(j n i:ℝ)-d n|≤C*sqrt (d n))
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n ∧ q≤(ν n).real {2}) :
    let A n := K (j n) (d n) (thresholdCDF (ν n))
    let B n := b (j n) (d n) (thresholdCDF (ν n))
    (∀ᶠ n in atTop,0<B n) → Tendsto (fun n : ℕ => n*(B n)^3/A n) atTop atTop →
    Tendsto (fun n : ℕ => (d n)^5/n) atTop (𝓝 0) ∧ Tendsto (fun n : ℕ => (d n)^4/n) atTop (𝓝 0) := by
  intro A B bpos large
  obtain ⟨k,D,_,kp,Dp,_,model⟩ := true_prescribed_maximizer c C q β qp βp βq β1
  let Λ (n : ℕ) := n*(B n)^3/A n
  have lim := ((tendsto_inv_atTop_zero (𝕜:=ℝ)).comp large).const_mul (D^3/k)
  rw [mul_zero] at lim
  have five : Tendsto (fun n : ℕ => (d n)^5/n) atTop (𝓝 0) := by
    apply squeeze_zero' ((dg.eventually_gt_atTop 0).mono fun n dp => div_nonneg (pow_nonneg dp.le 5) (Nat.cast_nonneg _)) _ lim
    filter_upwards [dg.eventually model,degrees,atoms,bpos,dg.eventually_gt_atTop 0,eventually_gt_atTop (0:ℕ)]
      with n all deg atms bp dp nz
    obtain ⟨coef,_,hi,_,_⟩ := all n nz (j n) deg.1 deg.2.1 deg.2.2 (ν n) atms.1 atms.2.1 atms.2.2
    change k*(d n)^2≤A n at coef
    change |B n|≤D/d n at hi
    have ap := (mul_pos kp (sq_pos_of_pos dp)).trans_le coef
    have np : 0<(n:ℝ) := by exact_mod_cast nz
    have step := pow_le_pow_left₀ (mul_nonneg bp.le dp.le) ((le_div_iff₀ dp).mp ((le_abs_self _).trans hi)) 3
    have v : (d n)^5*(B n)^3≤(D^3/k)*A n := by
      have upper := mul_le_mul_of_nonneg_left coef (div_nonneg (pow_nonneg Dp.le 3) kp.le)
      have lo := mul_le_mul_of_nonneg_right step (sq_nonneg (d n))
      calc (d n)^5*(B n)^3 ≤ D^3*(d n)^2 := by linarith only [lo]
           _ = (D^3/k)*(k*(d n)^2) := by field_simp; ring
           _ ≤ _ := upper
    change (d n)^5/n≤(D^3/k)*(n*(B n)^3/A n)⁻¹
    rw [inv_div]
    calc (d n)^5/n ≤ ((D^3/k)*A n)/(n*(B n)^3) := by
           apply (le_div_iff₀ (mul_pos np (pow_pos bp 3))).mpr
           calc (d n)^5/n*(n*(B n)^3) = (d n)^5*(B n)^3 := by field_simp; ring
                _ ≤ _ := v
         _ = _ := by ring
  refine ⟨five,squeeze_zero' (.of_forall (fun n => div_nonneg (by positivity) (Nat.cast_nonneg _))) ?_ five⟩
  filter_upwards [dg.eventually_ge_atTop 1] with n d1
  exact div_le_div_of_nonneg_right (pow_le_pow_right₀ d1 (by decide : 4≤5)) (Nat.cast_nonneg _)
end GTAll.Prescribed
