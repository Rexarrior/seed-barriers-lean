import GTAll.PrescribedResidualGraphSurvival
import GTAll.PrescribedResidualTolerance
import GTAll.PrescribedProportionalDeficiency
import GTAll.PrescribedGaussianLatePassage
import GTAll.PrescribedEndpointTarget
import GTAll.PrescribedGraphSurvivalPrice
import GTAll.PrescribedGaussianConditionedComparison

namespace GTAll.Prescribed
open Filter Topology Real Finset MeasureTheory Set GTAll.ERCenter GTAll.Clocks GTAll.ClockMargins GTAll.Endpoints GTAll.GraphPorts GTAll.GaussianLimit
local instance gaussianResidualSeedSpace (n : ℕ) : MeasurableSpace (Finset (Fin n)) := ⊤
local instance gaussianResidualSeedDiscrete (n : ℕ) : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩
set_option maxHeartbeats 1000000

/-- On the original uniformly simple graph, the Gaussian approximation
holds uniformly in every integer seed budget for a moving terminal
target inside the concentration interval of the true endpoint count. -/
theorem gaussian_window_up_to_residual_target (c C q β κ : ℝ) (cp : 0<c)
    (qp : 0<q) (βp : 0<β) (βq : β<q) (βu : β<1) (κp : 0<κ) (target : ℕ → ℕ) (e : ℕ → ℝ)
    (j : ∀ n,Fin n → ℕ) (d z : ℕ → ℝ)
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (dg : Tendsto d atTop atTop)
    (k : ℕ → ℕ) (idx : ∀ n,Fin (endCount (k n)) ≃ (Σ i,Fin (j n i)))
    [∀ n,Fintype (DegreeGraphs (fun e => (idx n e).1))] [∀ n,Nonempty (DegreeGraphs (fun e => (idx n e).1))]
    [∀ n,MeasurableSpace (DegreeGraphs (fun e => (idx n e).1))] [∀ n,DiscreteMeasurableSpace (DegreeGraphs (fun e => (idx n e).1))]
    (degrees : ∀ᶠ n in atTop,(∀ i,0<j n i) ∧ mean (fun i => (j n i:ℝ))=d n ∧
      ∀ i,|(j n i:ℝ)-d n|≤C*sqrt (d n))
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n ∧ q≤(ν n).real {2})
    (precision : Tendsto (fun n : ℕ => (n:ℝ)*(e n)^2/(d n)^2) atTop atTop)
    (room : ∀ᶠ n : ℕ in atTop,0<e n ∧ ⌈κ*n⌉₊≤target n ∧
      target n≤⌈(n:ℝ)-n*binomialDeficiency (j n) β (ν n)-n*e n⌉₊) :
    let F n := response (j n) (d n) (thresholdCDF (ν n))
    let B n := b (j n) (d n) (thresholdCDF (ν n))
    let A n := K (j n) (d n) (thresholdCDF (ν n))
    let α n := GTAll.barrier (F n) (z n)
    (∀ᶠ n in atTop,z n∈Icc 0 β ∧ ∀ y∈Icc 0 β,GTAll.barrier (F n) y≤α n) →
    (∀ᶠ n in atTop,0<B n) → Tendsto (fun n : ℕ => n*(B n)^3/A n) atTop atTop →
    let w (n : ℕ) := sqrt (n*(B n/A n))
    let x (n : ℕ) (a : Fin (n+1)) := ((a.val:ℝ)-n*α n)/w n
    let f (n : ℕ) := prescribedIgnition (j n) (fun _ => ν n) (idx n) (target n)
    ∀ ε>0,∀ᶠ n in atTop,∀ a : Fin (n+1),|f n a-standardCDF (x n a)|<ε := by
  intro F B A α mx bp strong w x f
  let J (n : ℕ) := (d n)^2+log ((n:ℝ)+2)
  let h n := (A n*J n/n)^((6:ℝ)⁻¹)/A n
  let r n := max (h n) (clockTime (16*(B n/A n)))
  let Ψ (n : ℕ) := sqrt (n*J n/A n)
  let η (n : ℕ) := exp (96*(d n)^2-n/(d n)^2)+2*exp (96*(d n)^2-2*n*(e n)^2)
  have graph : ∀ᶠ n in atTop,Nonempty (DegreeGraphs (fun v => (idx n v).1)) := .of_forall (fun _ => inferInstance)
  obtain ⟨⟨lo,lp,coef⟩,bz,cent,wgrow,rounded⟩ :=
    physical_gaussian_source_scales c C q β qp βp βq βu j d z ν dg degrees atoms mx bp strong
  have sparse := (original_gaussian_degree_sparsity c C q β qp βp βq βu j d ν dg degrees atoms bp strong).2
  have pay := residual_terminal_prices dg sparse precision
  have cut := (gaussian_comparison_horizon lp (by norm_num : (0:ℝ)<4) dg sparse coef bp bz).1
  have inputs := gaussian_late_comparison_inputs lp dg sparse coef bp bz cent strong zero_lt_one zero_lt_one βp βu
  have compare := gaussian_survival_conditioned_at_comparison_time c C q β cp qp βp βq βu j d z ν dg k idx
    graph degrees atoms mx bp strong
  obtain ⟨L,_,γ,_,paidLate,late⟩ := original_gaussian_late_passage c C q β cp qp βp βq βu j d z ν dg k idx
    graph degrees atoms mx bp strong
  let cost (n : ℕ) := exp (96*(d n)^2)*(L*n^2*exp (-γ*Ψ n)+L*d n*exp (-γ*n))
  have prices : Tendsto (fun n => cost n+η n) atTop (𝓝 0) := by simpa only [add_zero] using paidLate.add pay
  have power := (tendsto_pow_atTop (by decide : 2≠0)).comp dg
  have κbound := power.eventually_gt_atTop ((1+earlyCoefficient 1 1)/κ)
  have bounded (X ε : ℝ) (ep : 0<ε) : ∀ᶠ n in atTop,∀ a,|x n a|≤X → |f n a-standardCDF (x n a)|<ε := by
    filter_upwards [inputs X,late X,compare X (ε/2) (half_pos ep),dg.eventually (residual_graph_ignition_vs_survival C β βp.le βu),
      room,prices.eventually (gt_mem_nhds (half_pos ep)),κbound,cut.eventually (gt_mem_nhds zero_lt_one),
      dg.eventually_gt_atTop 0,degrees,atoms,eventually_gt_atTop (0:ℕ)] with n inp rare comp pr allowed price kbig tiny dp deg atms nz
    obtain ⟨_,pop,hp,_,_,_,_,_,_,_,bud⟩ := inp
    have transfer := (prescribed_original_clock_drift nz (j n) (idx n) dp deg.2.1 (ν n) 0 (le_refl (0:ℝ))).1
    let i : Fin n := ⟨0,nz⟩
    letI : Nonempty (Fin n) := ⟨i⟩
    letI : Nonempty (Fin (endCount (k n))) := ⟨(idx n).symm ⟨i,⟨0,deg.1 i⟩⟩⟩
    have np : 0<(n:ℝ) := by exact_mod_cast nz
    have hn : 0≤r n := hp.le.trans (le_max_left _ _)
    change (d n)^2*r n<1 at tiny
    change (1+earlyCoefficient 1 1)/κ<(d n)^2 at kbig
    have rsmall : r n≤1/(d n)^2 := (le_div_iff₀ (sq_pos_of_pos dp)).mpr (by rw [mul_comm]; exact tiny.le)
    have lips := parameter_lipschitz (le_refl (0:ℝ)) hn
    have hthin : hitProb (r n)≤1/(d n)^2 :=
      (show hitProb (r n)≤r n by simpa only [show hitProb 0=0 by simp [hitProb],sub_zero] using lips).trans rsmall
    have ones : (ν n).real {1}≤1/d n := atms.2.1.trans_le (div_le_div_of_nonneg_right
      (sub_le_self _ (div_nonneg cp.le dp.le)) dp.le)
    intro a coord
    obtain ⟨apos,budget⟩ := bud a coord
    have cap := budget.trans (mul_le_mul_of_nonneg_left rsmall np.le)
    have base : 1+earlyCoefficient 1 1<κ*(d n)^2 := by linarith only [(div_lt_iff₀ κp).mp kbig]
    have small : (1+earlyCoefficient 1 1)/(d n)^2<κ := (div_lt_iff₀ (sq_pos_of_pos dp)).mpr base
    have early : (a.val:ℝ)+earlyCoefficient 1 1*((n:ℝ)/(d n)^2)<(⌈κ*n⌉₊:ℝ) := by
      apply lt_of_lt_of_le _ (Nat.le_ceil _)
      calc (a.val:ℝ)+earlyCoefficient 1 1*((n:ℝ)/(d n)^2) ≤ n*(1/(d n)^2)+earlyCoefficient 1 1*((n:ℝ)/(d n)^2) := add_le_add_right cap _
           _ = n*((1+earlyCoefficient 1 1)/(d n)^2) := by ring
           _ < κ*n := (mul_lt_mul_of_pos_left small np).trans_eq (mul_comm _ _)
    let P := inputLaw (j n) (fun _ => ν n) a.val (by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ a.isLt)
    let S := completedSimpleEvent (idx n)
    let surv := P.real (passedPhysicalHorizon (idx n) (r n) ∩ S)/P.real S
    have g := pr n (k n) (j n) (idx n) transfer pop deg.2.2 deg.1 (ν n) a (target n) (r n) (e n)
      hn hthin atms.1 ones apos allowed.1 (early.trans_le (Nat.cast_le.mpr allowed.2.1)) allowed.2.2
    have gap : |f n a-surv|≤cost n+η n := g.trans ((add_le_add_right (add_le_add_right (rare a coord) _) _).trans_eq
      (by dsimp only [η,cost]; ring))
    have normal : |surv-standardCDF (x n a)|<ε/2 := comp a coord
    exact (abs_sub_le (f n a) surv (standardCDF (x n a))).trans_lt
      ((add_lt_add (gap.trans_lt price) normal).trans_eq (add_halves ε))
  apply uniform_integer_budgets f (fun n : ℕ => n*α n) w (wgrow.eventually_gt_atTop 0)
    (fun n => prescribed_ignition_monotone (j n) (fun _ => ν n) (idx n) (target n))
    (fun n a => ⟨measureReal_nonneg,measureReal_le_one⟩)
  intro v
  let a (n : ℕ) : Fin (n+1) := ⟨min ⌊(n:ℝ)*α n+v*w n⌋₊ n,Nat.lt_succ_of_le (min_le_right ..)⟩
  have pos : Tendsto (fun n => x n (a n)) atTop (𝓝 v) := rounded v
  have limit := (continuous_standardCDF.tendsto v).comp pos
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  filter_upwards [Metric.tendsto_nhds.mp pos 1 zero_lt_one,Metric.tendsto_nhds.mp limit (ε/2) (half_pos ep),
    bounded (|v|+1) (ε/2) (half_pos ep)] with n near dc atn
  rw [Real.dist_eq] at near dc ⊢
  have inside : |x n (a n)|≤|v|+1 := by
    calc |x n (a n)| = |(x n (a n)-v)+v| := by rw [sub_add_cancel]
         _ ≤ |x n (a n)-v|+|v| := abs_add _ _
         _ ≤ _ := by linarith only [near]
  exact (abs_sub_le (f n (a n)) (standardCDF (x n (a n))) (standardCDF v)).trans_lt
    ((add_lt_add (atn (a n) inside) dc).trans_eq (add_halves ε))
end GTAll.Prescribed
