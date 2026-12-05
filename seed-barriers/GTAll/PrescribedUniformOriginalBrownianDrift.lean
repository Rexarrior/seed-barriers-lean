import GTAll.PrescribedOriginalBrownianClockDrift
import GTAll.PrescribedCompactBudgetUniformity
namespace GTAll.Prescribed
open Set Filter Topology Real MeasureTheory GTAll.Clocks GTAll.ClockMargins GTAll.ERCenter

/-- Uniform physical deterministic drift on the compact time interval,
obtained without replacing the original degree list at a subsequence of
system sizes. The deterministic choices of test times stay inside the interval. -/
theorem original_brownian_drift_on_compact (c C q : ℝ) (qp : 0<q)
    (j : ∀ n,Fin n → ℕ) (d : ℕ → ℝ) (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)]
    (k : ℕ → ℕ) (idx : ∀ n,Fin (endCount (k n)) ≃ (Σ i,Fin (j n i)))
    (dg : Tendsto d atTop atTop) (growth : Tendsto (fun n : ℕ => d n^4/n) atTop (𝓝 0))
    (degrees : ∀ᶠ n in atTop,(∀ i,0<j n i) ∧ mean (fun i => (j n i:ℝ))=d n ∧
      ∀ i,|(j n i:ℝ)-d n|≤C*sqrt (d n))
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n ∧ q≤(ν n).real {2})
    (a : ℕ → ℕ) (R x ℓ : ℝ) (rp : 0≤R) :
    let g n := thresholdCDF (ν n)
    let A n := K (j n) (d n) (g n)
    let D n := b (j n) (d n) (g n)
    let U (n : ℕ) := brownianSeedUnit n (A n)
    let u (n : ℕ) := brownianClockUnit n (A n)
    Tendsto (fun n => (a n:ℝ)/U n) atTop (𝓝 x) → Tendsto (fun n => D n*U n) atTop (𝓝 ℓ) →
    ∀ ε>0,∀ᶠ n in atTop,∀ s∈Icc 0 R,
      |testDrift (k:=k n) (j n) (fun _ => ν n) (a n) (s*u n)/(d n*U n)-(x-ℓ*s+s^2/2)|<ε := by
  intro g A D U u height slope
  let clip (s : ℝ) := max 0 (min s R)
  let drift (s : ℝ) := x-ℓ*s+s^2/2
  let obs (n : ℕ) (s : ℝ) := testDrift (k:=k n) (j n) (fun _ => ν n) (a n) (clip s*u n)/(d n*U n)
  have cc : Continuous clip := continuous_const.max (continuous_id.min continuous_const)
  have cd : Continuous drift := (continuous_const.sub (continuous_const.mul continuous_id)).add ((continuous_id.pow 2).div_const 2)
  have all := GTAll.GaussianLimit.uniform_on_bounded_coordinates (fun (_ : ℕ) (s : ℝ) => s) obs
    (drift ∘ clip) (cd.comp cc) (fun y => ⟨fun _ => y,tendsto_const_nhds⟩)
    (fun s y lim => original_brownian_drift_at_moving_times c C q qp j d ν k idx dg growth degrees atoms a
      (clip ∘ s) R (clip y) x ℓ (.of_forall (fun n => ⟨le_max_left _ _,max_le rp (min_le_right _ _)⟩))
      (cc.continuousAt.tendsto.comp lim) height slope) R
  intro ε ep
  filter_upwards [all ε ep] with n wall
  intro s hs
  have id : clip s=s := by simp only [clip,min_eq_left hs.2,max_eq_right hs.1]
  simpa only [obs,Function.comp_apply,id,drift] using wall s (by simpa only [abs_of_nonneg hs.1] using hs.2)
end GTAll.Prescribed
