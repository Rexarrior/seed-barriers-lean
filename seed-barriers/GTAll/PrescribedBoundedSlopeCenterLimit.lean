import GTAll.PrescribedSequentialCenter
import GTAll.PrescribedBrownianUnits
import GTAll.PrescribedWindowMaximizer

namespace GTAll.Prescribed
open Real Set Filter Topology MeasureTheory GTAll.ERCenter

/-- Uniform vanishing of the printed sequential height displacement on
the observed degree lists, including nonpositive and oscillating slopes.
The accessible center is the actual supremum, and the bound is independent
of the seed budget, even for real budgets outside the physical grid. -/
theorem original_bounded_slope_center_error (c C q β : ℝ) (qp : 0<q)
    (βp : 0<β) (βq : β<q) (β1 : β<1)
    (j : ∀ n,Fin n → ℕ) (d : ℕ → ℝ) (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)]
    (dg : Tendsto d atTop atTop) (sparse : Tendsto (fun n : ℕ => d n^4/n) atTop (𝓝 0))
    (degrees : ∀ᶠ n in atTop,(∀ i,0<j n i) ∧ mean (fun i => (j n i:ℝ))=d n ∧ ∀ i,|(j n i:ℝ)-d n|≤C*sqrt (d n))
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n ∧ q≤(ν n).real {2}) :
    let F n := response (j n) (d n) (thresholdCDF (ν n))
    let D n := b (j n) (d n) (thresholdCDF (ν n))
    let A n := K (j n) (d n) (thresholdCDF (ν n))
    let U (n : ℕ) := brownianSeedUnit n (A n)
    let α n := sSup (GTAll.barrier (F n) '' Icc 0 β)
    let l n := D n*U n
    ∀ H : ℝ,(∀ᶠ n in atTop,|l n|≤H) → ∀ ε>0,∀ᶠ n : ℕ in atTop,∀ a : ℝ,
      |(a-n*α n)/U n+(max (l n) 0)^2/2-a/U n|<ε := by
  intro F D A U α l H bound
  obtain ⟨lo,_,_,lp,_,_,model⟩ := true_prescribed_maximizer c C q β qp βp βq β1
  obtain ⟨E,ep,displace⟩ := sequential_center_displacement c C q β qp βp βq β1
  have coef : ∀ᶠ n : ℕ in atTop,lo*(d n)^2≤A n ∧ A n≤4*(d n)^2 := by
    filter_upwards [dg.eventually model,degrees,atoms,eventually_gt_atTop (0:ℕ)] with n m dd aa nz
    have out := m n nz (j n) dd.1 dd.2.1 dd.2.2 (ν n) aa.1 aa.2.1 aa.2.2
    exact ⟨out.1,out.2.1⟩
  have grow := (brownian_scales lp dg sparse coef).1
  have vanish := ((tendsto_inv_atTop_zero (𝕜:=ℝ)).comp grow).const_mul (E*H^3)
  rw [mul_zero] at vanish
  intro ε εp
  filter_upwards [dg.eventually model,dg.eventually displace,degrees,atoms,bound,vanish.eventually (gt_mem_nhds εp),
    dg.eventually_ge_atTop 1,grow.eventually_gt_atTop 0,eventually_gt_atTop (0:ℕ)] with n m step dd aa cap price one up nz
  obtain ⟨z,zm,zmax⟩ := (m n nz (j n) dd.1 dd.2.1 dd.2.2 (ν n) aa.1 aa.2.1 aa.2.2).2.2.2.1
  have center : α n=GTAll.barrier (F n) z := IsGreatest.csSup_eq
    ⟨⟨z,zm,rfl⟩,fun _ ⟨y,hy,ey⟩ => ey ▸ zmax y hy⟩
  intro a
  rw [center]
  have paid := step n nz (j n) dd.1 dd.2.1 dd.2.2 (ν n) aa.1 aa.2.1 aa.2.2 z zm zmax a
  have size := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg (l n)) cap 3) ep.le
  have den : U n≤U n*d n := le_mul_of_one_le_right up.le one
  have non : 0≤E*H^3 := mul_nonneg ep.le (pow_nonneg ((abs_nonneg _).trans cap) _)
  have bnd := (div_le_div_of_nonneg_right size (up.le.trans den)).trans (div_le_div_of_nonneg_left non up den)
  exact paid.trans_lt (bnd.trans_lt (by simpa only [div_eq_mul_inv] using price))
end GTAll.Prescribed
