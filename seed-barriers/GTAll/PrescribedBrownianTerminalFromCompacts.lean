import GTAll.PrescribedBrownianGraphRadiusGap
import GTAll.PrescribedCompactTerminalPassage
import GTAll.PrescribedBrownianFullBridge
namespace GTAll.Prescribed
open GTAll.ClockQueue
open Filter Topology Real Finset MeasureTheory Set GTAll.ERCenter GTAll.Clocks GTAll.ClockMargins GTAll.Endpoints GTAll.GraphPorts GTAll.GaussianLimit
attribute [local instance] parabolicTerminalSeedSpace parabolicTerminalSeedDiscrete
set_option maxHeartbeats 1000000

/-- Moving from the physical compact clock to graph ignition. The compact
limit is the only process input. No terminal probability or estimate for
late survival is assumed. -/
theorem original_brownian_terminal_from_compact_limits (c C q β κ : ℝ) (cp : 0<c)
    (qp : 0<q) (βp : 0<β) (βq : β<q) (βu : β<1) (κp : 0<κ) (κq : κ<q)
    (j : ∀ n,Fin n → ℕ) (d : ℕ → ℝ)
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (dg : Tendsto d atTop atTop)
    (k : ℕ → ℕ) (idx : ∀ n,Fin (endCount (k n)) ≃ (Σ i,Fin (j n i)))
    [∀ n,Fintype (DegreeGraphs (fun e => (idx n e).1))] [∀ n,Nonempty (DegreeGraphs (fun e => (idx n e).1))]
    [∀ n,MeasurableSpace (DegreeGraphs (fun e => (idx n e).1))] [∀ n,DiscreteMeasurableSpace (DegreeGraphs (fun e => (idx n e).1))]
    (a : ∀ n,Fin (n+1)) (degrees : ∀ᶠ n in atTop,(∀ i,0<j n i) ∧ mean (fun i => (j n i:ℝ))=d n ∧
      ∀ i,|(j n i:ℝ)-d n|≤C*sqrt (d n))
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n ∧ q≤(ν n).real {2}) :
    let B n := b (j n) (d n) (thresholdCDF (ν n))
    let A n := K (j n) (d n) (thresholdCDF (ν n))
    let U (n : ℕ) := brownianSeedUnit n (A n)
    let u (n : ℕ) := brownianClockUnit n (A n)
    let P n := inputLaw (j n) (fun _ => ν n) (a n) (by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ (a n).isLt)
    let f n := prescribedIgnition (j n) (fun _ => ν n) (idx n) ⌈κ*n⌉₊ (a n)
    let compact (R n : ℕ) := (P n).real (passedPhysicalHorizon (idx n) (R*u n))
    Tendsto (fun n : ℕ => (d n)^4/n) atTop (𝓝 0) →
    ∀ x ℓ : ℝ,Tendsto (fun n => ((a n).val:ℝ)/U n) atTop (𝓝 x) →
    Tendsto (fun n => B n*U n) atTop (𝓝 ℓ) →
    ∀ (v : ℕ → ℝ) (p : ℝ),(∀ R : ℕ,0<R → Tendsto (compact R) atTop (𝓝 (v R))) →
    Tendsto v atTop (𝓝 p) → Tendsto f atTop (𝓝 p) := by
  intro B A U u P f compact sparse x ℓ height slope v p finite globalLim
  let X := |x|+1
  let H := |ℓ|+1
  obtain ⟨lo,_,_,lp,_,_,model⟩ := true_prescribed_maximizer c C q β qp βp βq βu
  have coef : ∀ᶠ n in atTop,lo*(d n)^2≤A n ∧ A n≤4*(d n)^2 := by
    filter_upwards [dg.eventually model,degrees,atoms,eventually_gt_atTop (0:ℕ)] with n m deg law nz
    have x := m n nz (j n) deg.1 deg.2.1 deg.2.2 (ν n) law.1 law.2.1 law.2.2
    exact ⟨x.1,x.2.1⟩
  have grow := (brownian_scales lp dg sparse coef).1
  have bound : ∀ᶠ n in atTop,|B n*U n|≤H := (slope.abs.eventually (gt_mem_nhds (show |ℓ|<H by dsimp [H]; linarith))).mono fun _ v => v.le
  have budget : ∀ᶠ n in atTop,((a n).val:ℝ)≤X*U n := by
    filter_upwards [grow.eventually_gt_atTop 0,height.eventually (gt_mem_nhds (show x<X by dsimp [X]; linarith only [le_abs_self x]))] with n pos b
    exact ((div_lt_iff₀ pos).mp b).le
  obtain ⟨Z,zp,close⟩ := physical_graph_terminal_radius_gap c C q β κ cp qp βp βq βu κp κq j d ν dg k idx a degrees atoms sparse X H (by dsimp [X]; positivity) (budget.and bound)
  exact terminal_limit_from_compact_stops f compact v p (3*Z) (max 1 (16*H)) (by positivity) finite globalLim close
end GTAll.Prescribed
