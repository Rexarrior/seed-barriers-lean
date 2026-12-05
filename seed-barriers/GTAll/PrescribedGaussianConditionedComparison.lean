import GTAll.PrescribedGaussianPairingSurvival
import GTAll.PrescribedConditionedSurvival
import GTAll.PrescribedComparisonCap

namespace GTAll.Prescribed
open Filter Topology MeasureTheory Real Set GTAll.ERCenter GTAll.Clocks GTAll.ClockMargins GTAll.GaussianLimit
local instance conditionedComparisonSeedSpace (n : ℕ) : MeasurableSpace (Finset (Fin n)) := ⊤
local instance conditionedComparisonSeedDiscrete (n : ℕ) : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩

/-- The Gaussian survival probability at the printed comparison horizon on the law
of a simple physical matching, uniformly over bounded exact seed coordinates.
Graphicality and the even stub indexing are the original terminal hypotheses. -/
theorem gaussian_survival_conditioned_at_comparison_time (c C q₀ β : ℝ) (cp : 0<c)
    (qp : 0<q₀) (βp : 0<β) (βq : β<q₀) (β1 : β<1)
    (j : ∀ n,Fin n → ℕ) (d z : ℕ → ℝ)
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (dg : Tendsto d atTop atTop)
    (k : ℕ → ℕ) (idx : ∀ n,Fin (endCount (k n)) ≃ (Σ i,Fin (j n i)))
    (graphical : ∀ᶠ n in atTop,Nonempty (GTAll.GraphPorts.DegreeGraphs (fun e => (idx n e).1)))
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
    let J (n : ℕ) := (d n)^2+log ((n:ℝ)+2)
    let u n := clockTime (16*t n)
    let r n := max ((A n*J n/n)^((6:ℝ)⁻¹)/A n) (u n)
    let x (n : ℕ) (a : Fin (n+1)) := ((a.val:ℝ)-n*α n)/w n
    let survival (n : ℕ) (a : Fin (n+1)) :=
      let P := inputLaw (j n) (fun _ => ν n) a.val (by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ a.isLt)
      P.real (passedPhysicalHorizon (idx n) (r n) ∩ completedSimpleEvent (idx n))/P.real (completedSimpleEvent (idx n))
    ∀ X : ℝ,∀ ε>0,∀ᶠ n in atTop,∀ a,|x n a|≤X → |survival n a-standardCDF (x n a)|<ε := by
  intro g F B A α t w mx bp strong J u r x survival X ε ep
  obtain ⟨lo,D,_,lp,Dp,_,model⟩ := true_prescribed_maximizer c C q₀ β qp βp βq β1
  have data : ∀ᶠ n in atTop,(lo*(d n)^2≤A n ∧ A n≤4*(d n)^2) ∧ B n≤D/d n := by
    filter_upwards [dg.eventually model,degrees,atoms,eventually_gt_atTop (0:ℕ)] with n all deg atms nz
    have base := all n nz (j n) deg.1 deg.2.1 deg.2.2 (ν n) atms.1 atms.2.1 atms.2.2
    exact ⟨⟨base.1,base.2.1⟩,(le_abs_self _).trans base.2.2.1⟩
  have dp := dg.eventually_gt_atTop 0
  have kz := (data.and dp).mono (fun n v => (mul_pos lp (sq_pos_of_pos v.2)).trans_le v.1.1.1)
  have s := ((tendsto_inv_atTop_zero (𝕜:=ℝ)).comp dg).const_mul D
  rw [mul_zero] at s
  have bz : Tendsto B atTop (𝓝 0) := squeeze_zero' (bp.mono fun _ v => v.le)
    (data.mono fun n v => v.2.trans_eq (by dsimp only [Function.comp_apply]; ring)) s
  have sparse := (original_gaussian_degree_sparsity c C q₀ β qp βp βq β1 j d ν dg degrees atoms bp strong).2
  have dn : Tendsto (fun n : ℕ => d n/n) atTop (𝓝 0) := by
    apply squeeze_zero' (dp.mono fun n dpos => div_nonneg dpos.le (Nat.cast_nonneg _)) _ sparse
    filter_upwards [dg.eventually_ge_atTop 1] with n one
    have dd : d n≤(d n)^4 := by
      simpa only [pow_one] using (pow_le_pow_right₀ one (by decide : 1≤4))
    exact div_le_div_of_nonneg_right dd (Nat.cast_nonneg _)
  obtain ⟨small,cut⟩ := gaussian_comparison_horizon lp (by norm_num : (0:ℝ)<4) dg sparse
    (data.mono fun _ v => v.1) bp bz
  have par := cut 1 zero_lt_one
  have big := gaussian_comparison_many_pairs (h:=r) dg bz strong (by
    filter_upwards [bp,kz,par] with n bpos kp interval
    exact ⟨bpos,kp,interval.1,le_max_right _ _⟩)
  have rn : ∀ᶠ n in atTop,0≤r n := by
    filter_upwards [bp,kz,par] with n bpos kp interval
    have cl := clock_inverse (mul_nonneg (by norm_num : (0:ℝ)≤16) (div_nonneg bpos.le kp.le)) interval.1 (by norm_num : (1/2:ℝ)<1)
    exact cl.1.trans (le_max_right _ _)
  have mass : ∀ᶠ n in atTop,(endCount (k n):ℝ)=n*d n := by
    filter_upwards [degrees,dp,eventually_gt_atTop (0:ℕ)] with n deg dpos nz
    exact (prescribed_original_clock_drift nz (j n) (idx n) dpos deg.2.1 (ν n) 0 (le_refl (0:ℝ))).1
  obtain ⟨caps,_,_,paid⟩ := comparison_cap_limits k mass dg dn big rn small
  have half := original_survival_at_comparison_time c C q₀ β cp qp βp βq β1 j d z ν dg k idx
    degrees atoms mx bp strong X (ε/2) (half_pos ep)
  filter_upwards [graphical,degrees,mass,caps,rn,half,paid.eventually (gt_mem_nhds (half_pos ep)),
    dg.eventually_ge_atTop (|C|^2)] with n graph deg M cap h0 approx cheap bigD
  intro a hx
  let i : Fin n := ⟨0,cap.2.1⟩
  letI : Nonempty (Fin (endCount (k n))) := ⟨(idx n).symm ⟨i,⟨0,deg.1 i⟩⟩⟩
  letI (v : Fin n) : IsProbabilityMeasure ((fun _ : Fin n => ν n) v) := inferInstanceAs (IsProbabilityMeasure (ν n))
  have dcap (v) : (j n v:ℝ)≤2*d n := by
    have sq := sqrt_le_sqrt bigD
    rw [sqrt_sq (abs_nonneg C)] at sq
    have smallC := mul_le_mul_of_nonneg_right ((le_abs_self C).trans sq) (sqrt_nonneg (d n))
    rw [mul_self_sqrt (zero_le_one.trans cap.1)] at smallC
    linarith only [(abs_le.mp (deg.2.2 v)).2,smallC]
  let ha : a.val≤Fintype.card (Fin n) := by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ a.isLt
  let P := inputLaw (j n) (fun _ => ν n) a.val ha
  let event := passedPhysicalHorizon (idx n) (r n)
  have first := physical_conditioned_survival_gap (j n) (idx n) (fun _ => ν n) graph _ cap.1 cap.2.1 M
    dcap cap.2.2.2.1 cap.2.2.1 cap.2.2.2.2 h0 a.val ha
  have second : |P.real event-standardCDF (x n a)|<ε/2 := approx a hx
  have dist : |survival n a-P.real event|<ε/2 := first.trans_lt cheap
  calc |survival n a-standardCDF (x n a)| ≤ |survival n a-P.real event|+|P.real event-standardCDF (x n a)| :=
         abs_sub_le _ _ _
       _ < ε := by linarith only [dist,second]
end GTAll.Prescribed
