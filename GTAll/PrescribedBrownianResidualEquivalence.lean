import GTAll.PrescribedPaidResidualDisagreement
import GTAll.PrescribedResidualTolerance
import GTAll.PrescribedProportionalDeficiency
import GTAll.PrescribedBrownianLatePassage
import GTAll.PrescribedBrownianLateInputs
import GTAll.PrescribedEmptySeedStop
namespace GTAll.Prescribed
open Filter Topology MeasureTheory Real Set GTAll.ERCenter GTAll.Clocks GTAll.ClockMargins GTAll.GraphPorts
local instance residualBrownianSeedSpace (n : ℕ) : MeasurableSpace (Finset (Fin n)) := ⊤
local instance residualBrownianSeedDiscrete (n : ℕ) : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩

/-- Equation (pw-equivalence) in the Brownian window, in the original
symmetric-difference sense. The error cutoff is uniform in all integer
seed budgets up to the fixed bound X a₀. -/
theorem brownian_residual_terminal_equivalence (c C q β κ : ℝ) (cp : 0<c)
    (qp : 0<q) (βp : 0<β) (βq : β<q) (βu : β<1) (κp : 0<κ) (target : ℕ → ℕ) (e : ℕ → ℝ)
    (j : ∀ n,Fin n → ℕ) (d : ℕ → ℝ)
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (dg : Tendsto d atTop atTop)
    (k : ℕ → ℕ) (idx : ∀ n,Fin (endCount (k n)) ≃ (Σ i,Fin (j n i)))
    (graphical : ∀ᶠ n in atTop,Nonempty (DegreeGraphs (fun e => (idx n e).1)))
    (degrees : ∀ᶠ n in atTop,(∀ i,0<j n i) ∧ mean (fun i => (j n i:ℝ))=d n ∧
      ∀ i,|(j n i:ℝ)-d n|≤C*sqrt (d n))
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n ∧ q≤(ν n).real {2})
    (precision : Tendsto (fun n : ℕ => (n:ℝ)*(e n)^2/(d n)^2) atTop atTop)
    (room : ∀ᶠ n : ℕ in atTop,0<e n ∧ ⌈κ*n⌉₊≤target n ∧
      target n≤⌈(n:ℝ)-n*binomialDeficiency (j n) β (ν n)-n*e n⌉₊) :
    let B n := b (j n) (d n) (thresholdCDF (ν n))
    let A n := K (j n) (d n) (thresholdCDF (ν n))
    let a₀ (n : ℕ) := brownianSeedUnit n (A n)
    Tendsto (fun n : ℕ => (d n)^4/n) atTop (𝓝 0) →
    ∀ H : ℝ,(∀ᶠ n in atTop,|B n*a₀ n|≤H) →
    let J (n : ℕ) := (d n)^2+log ((n:ℝ)+2)
    let h n := (A n*J n/n)^((6:ℝ)⁻¹)/A n
    ∀ X : ℝ,∀ ε>0,∀ᶠ n : ℕ in atTop,∀ a : Fin (n+1),(a.val:ℝ)≤X*a₀ n →
      let P := inputLaw (j n) (fun _ => ν n) a.val (by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ a.isLt)
      let S := completedSimpleEvent (idx n)
      P.real (terminalDisagreement (idx n) (h n) (target n))/P.real S<ε := by
  intro B A a₀ sparse H signed J h X ε ep
  obtain ⟨lo,_,_,lp,_,_,model⟩ := true_prescribed_maximizer c C q β qp βp βq βu
  have coef : ∀ᶠ n in atTop,lo*(d n)^2≤A n ∧ A n≤4*(d n)^2 := by
    filter_upwards [dg.eventually model,degrees,atoms,eventually_gt_atTop (0:ℕ)] with n m deg law nz
    have x := m n nz (j n) deg.1 deg.2.1 deg.2.2 (ν n) law.1 law.2.1 law.2.2
    exact ⟨x.1,x.2.1⟩
  have inputs := brownian_late_comparison_inputs lp dg sparse coef signed 1 zero_lt_one βp βu X
  obtain ⟨L,_,γ,_,paidLate,late⟩ := original_brownian_late_passage c C q β cp qp βp βq βu j d ν dg k idx graphical degrees atoms sparse H signed
  have pay := residual_terminal_prices dg sparse precision
  let Ψ (n : ℕ) := sqrt (n*J n/A n)
  let cost (n : ℕ) := exp (96*(d n)^2)*(L*n^2*exp (-γ*Ψ n)+L*d n*exp (-γ*n))
  let η (n : ℕ) := exp (96*(d n)^2-n/(d n)^2)+2*exp (96*(d n)^2-2*n*(e n)^2)
  have prices : Tendsto (fun n => cost n+η n) atTop (𝓝 0) := by simpa only [add_zero] using paidLate.add pay
  have large := ((tendsto_pow_atTop (by decide : 2≠0)).comp dg).eventually_gt_atTop ((1+earlyCoefficient 1 1)/κ)
  filter_upwards [inputs,late X,dg.eventually (paid_residual_terminal_disagreement C β βp.le βu),room,graphical,
    prices.eventually (gt_mem_nhds ep),large,dg.eventually_gt_atTop 0,degrees,atoms,eventually_gt_atTop (0:ℕ)]
    with n facts rare pr allowed graph price scale dp deg law nz
  obtain ⟨_,pop,hp,hsmall,_,_,_,_,_,_,bud⟩ := facts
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
  have chain := pr n (k n) (j n) (idx n) mass pop deg.2.2 deg.1 (ν n) a (target n) κ (h n) (e n)
    np dp κp hp.le hsmall (coord.trans bud) law.1 ones allowed.1 scale allowed.2.1 allowed.2.2
  exact chain.trans_lt (((add_le_add_right (add_le_add_right (rare a coord) _) _).trans_eq
    (by dsimp only [cost,η]; ring) : _≤cost n+η n).trans_lt price)
end GTAll.Prescribed
