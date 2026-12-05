import GTAll.PrescribedPaidDisagreement
import GTAll.PrescribedGaussianLatePassage
namespace GTAll.Prescribed
open Filter Topology MeasureTheory Real Set GTAll.ERCenter GTAll.Clocks GTAll.ClockMargins GTAll.GraphPorts
local instance equivalenceGaussianSeedSpace (n : ℕ) : MeasurableSpace (Finset (Fin n)) := ⊤
local instance equivalenceGaussianSeedDiscrete (n : ℕ) : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩

/-- Original macroscopic ignition and survival through the comparison time
disagree with vanishing probability, uniformly in exact bounded Gaussian
coordinates on the same completed simple matching. -/
theorem original_gaussian_terminal_equivalence (c C q β κ : ℝ) (cp : 0<c)
    (qp : 0<q) (βp : 0<β) (βq : β<q) (βu : β<1) (κp : 0<κ) (κq : κ<q)
    (j : ∀ n,Fin n → ℕ) (d z : ℕ → ℝ)
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (dg : Tendsto d atTop atTop)
    (k : ℕ → ℕ) (idx : ∀ n,Fin (endCount (k n)) ≃ (Σ i,Fin (j n i)))
    (graphical : ∀ᶠ n in atTop,Nonempty (DegreeGraphs (fun e => (idx n e).1)))
    (degrees : ∀ᶠ n in atTop,(∀ i,0<j n i) ∧ mean (fun i => (j n i:ℝ))=d n ∧
      ∀ i,|(j n i:ℝ)-d n|≤C*sqrt (d n))
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n ∧ q≤(ν n).real {2}) :
    let F n := response (j n) (d n) (thresholdCDF (ν n))
    let B n := b (j n) (d n) (thresholdCDF (ν n))
    let A n := K (j n) (d n) (thresholdCDF (ν n))
    let α n := GTAll.barrier (F n) (z n)
    (∀ᶠ n in atTop,z n∈Icc 0 β ∧ ∀ y∈Icc 0 β,GTAll.barrier (F n) y≤α n) →
    (∀ᶠ n in atTop,0<B n) → Tendsto (fun n : ℕ => n*(B n)^3/A n) atTop atTop →
    let J (n : ℕ) := (d n)^2+log ((n:ℝ)+2)
    let h n := (A n*J n/n)^((6:ℝ)⁻¹)/A n
    let r n := max (h n) (clockTime (16*(B n/A n)))
    ∀ X : ℝ,∀ ε>0,∀ᶠ n : ℕ in atTop,∀ a : Fin (n+1),
      |((a.val:ℝ)-n*α n)/sqrt (n*(B n/A n))|≤X →
      let P := inputLaw (j n) (fun _ => ν n) a.val (by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ a.isLt)
      let S := completedSimpleEvent (idx n)
      P.real (terminalDisagreement (idx n) (r n) ⌈κ*n⌉₊)/P.real S<ε := by
  intro F B A α mx bp strong J h r X ε ep
  let Ψ (n : ℕ) := sqrt (n*J n/A n)
  let e (n : ℕ) := (J n/n)^(1/4:ℝ)
  let η (n : ℕ) := exp (96*(d n)^2-n/(d n)^2)+2*exp (96*(d n)^2-2*n*(e n)^2)
  obtain ⟨⟨lo,lp,coef⟩,bz,cent,_,_⟩ :=
    physical_gaussian_source_scales c C q β qp βp βq βu j d z ν dg degrees atoms mx bp strong
  have sparse := (original_gaussian_degree_sparsity c C q β qp βp βq βu j d ν dg degrees atoms bp strong).2
  obtain ⟨_,_,room,pay⟩ := endpoint_target_below_count βp βu κp.le κq dg sparse j
    (degrees.mono fun _ h => h.2.2) ν (atoms.mono fun _ h => h.2.2)
  have cut := (gaussian_comparison_horizon lp (by norm_num : (0:ℝ)<4) dg sparse coef bp bz).1
  have inputs := gaussian_late_comparison_inputs lp dg sparse coef bp bz cent strong zero_lt_one zero_lt_one βp βu
  obtain ⟨L,_,γ,_,paidLate,late⟩ := original_gaussian_late_passage c C q β cp qp βp βq βu j d z ν dg k idx
    graphical degrees atoms mx bp strong
  let cost (n : ℕ) := exp (96*(d n)^2)*(L*n^2*exp (-γ*Ψ n)+L*d n*exp (-γ*n))
  have prices : Tendsto (fun n => cost n+η n) atTop (𝓝 0) := by simpa only [add_zero] using paidLate.add pay
  have power := (tendsto_pow_atTop (by decide : 2≠0)).comp dg
  have κbound := power.eventually_gt_atTop ((1+earlyCoefficient 1 1)/κ)
  filter_upwards [inputs X,late X,dg.eventually (paid_terminal_disagreement C β βp.le βu),
    room,graphical,prices.eventually (gt_mem_nhds ep),κbound,cut.eventually (gt_mem_nhds zero_lt_one),
    dg.eventually_gt_atTop 0,degrees,atoms,eventually_gt_atTop (0:ℕ)]
    with n facts rare pr target graph price scale tiny dp deg law nz
  obtain ⟨_,pop,hp,_,_,_,_,_,_,_,bud⟩ := facts
  have mass := (prescribed_original_clock_drift nz (j n) (idx n) dp deg.2.1 (ν n) 0 (le_refl (0:ℝ))).1
  let i : Fin n := ⟨0,nz⟩
  letI : Nonempty (Fin n) := ⟨i⟩
  letI : Nonempty (Fin (endCount (k n))) := ⟨(idx n).symm ⟨i,⟨0,deg.1 i⟩⟩⟩
  let G := DegreeGraphs (fun e => (idx n e).1)
  letI : Nonempty G := graph
  letI : Fintype G := Fintype.ofFinite _
  letI : MeasurableSpace G := ⊤
  letI : DiscreteMeasurableSpace G := ⟨fun _ => trivial⟩
  have np : 0<(n:ℝ) := by exact_mod_cast nz
  have ones : (ν n).real {1}≤1/d n := law.2.1.trans_le (div_le_div_of_nonneg_right
    (sub_le_self _ (div_nonneg cp.le dp.le)) dp.le)
  intro a coord P S
  have chain := pr n (k n) (j n) (idx n) mass pop deg.2.2 deg.1 (ν n) a κ (r n) (e n)
    np dp κp (hp.le.trans (le_max_left _ _)) tiny.le (bud a coord).2 law.1 ones target.1 scale target.2
  exact chain.trans_lt (((add_le_add_right (add_le_add_right (rare a coord) _) _).trans_eq
    (by dsimp only [cost,η]; ring) : _≤cost n+η n).trans_lt price)
end GTAll.Prescribed
