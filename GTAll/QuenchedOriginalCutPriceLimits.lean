import GTAll.QuenchedFiniteClosurePresentation
import GTAll.QuenchedObservedCutData
import GTAll.QuenchedOriginalCutReferenceTests
import GTAll.QuenchedCutStripRates
namespace GTAll.ERCenter
open Finset Set Filter Topology Real MeasureTheory GTAll.Marks GTAll.Service GTAll.Quenched GTAll.Clocks GTAll.Revealment GTAll.GaussianLimit
open Classical
attribute [local instance] errorSeedSpace errorSeedDiscrete
attribute [local irreducible] selectedCenter projectedCoefficients graphFromObservation closure frozenQueueStatistic earlyGraphSupremum fullTapeReferenceEvent
set_option maxHeartbeats 2000000

/-- The three random errors and the reference strict sign at each fixed
cut use the very same sampled observation and rounded seed budget.
The enlarged moving interval allows any fixed nonnegative constant C. -/
theorem observed_cut_prices_converge {d : ℕ → ℝ} {c qmin B L κ : ℝ} (y C : ℝ) (Cn : 0≤C)
    (cp : 0<c) (qp : 0<qmin) (kp : 0<κ) (kq : κ<qmin) (large : 1+16*c/qmin<L/2)
    (Bp : 0<B) (largeB : 4<(B*qmin/2)*(1/(2*c))^2)
    (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0))
    (ν : ℕ → Measure ℕ) (μ : ℕ → Measure Bool) [∀ n,IsProbabilityMeasure (ν n)] [∀ n,IsProbabilityMeasure (μ n)]
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n ∧ qmin≤(ν n).real {2})
    (edge : ∀ᶠ n in atTop,(μ n).real {true}=d n/n) :
    let P := referenceEnvironmentLaw ν μ
    let l := environmentFilter P
    let q n := (ν n).real {2}
    let z (i : EnvironmentPoint) := cutCoordinate i.2 c (d i.1) (q i.1) B y
    let u (i : EnvironmentPoint) := observedCutTolerance i.2 c (d i.1) (q i.1) B y
    let test (i : EnvironmentPoint) := observedCutTest i.2 c (d i.1) (q i.1) B y (μ i.1)
    let width (i : EnvironmentPoint) := u i+C/d i.1+1/sqrt (log i.1)
    Tendsto (fun i => test i (Ioi (-z i))) l (𝓝 (standardCDF (y/sqrt c))) ∧
      Tendsto (fun i => test i {x | |z i+x|≤width i}) l (𝓝 0) ∧
      Tendsto (fun i : EnvironmentPoint => observedCutTail i.2 c (d i.1) (q i.1) B y) l (𝓝 0) ∧
      Tendsto (fun i : EnvironmentPoint => observedCutMiddle i.2 c (d i.1) (q i.1) B y L κ (μ i.1)) l (𝓝 0) := by
  intro P l q z u test width
  have ref := original_full_tape_shifted_reference y 21 (by norm_num) cp qp Bp largeB pos lower upper ν μ
    (atoms.mono fun _ h => h.2.1) edge (atoms.mono fun _ h => h.2.2) (fun _ => 1) (fun _ => 1)
    (fun _ _ _ _ _ => 1) (fun _ _ _ _ _ => 0)
  have tol := original_cut_relative_tolerance y cp qp Bp largeB pos lower upper ν μ atoms edge (fun _ r H => cutOrders r H)
  have small : Tendsto u l (𝓝 0) := tol.1
  have aperture := observed_reference_aperture_vanishes P (component_window_rates pos lower upper).1 C u small
  have non : ∀ᶠ i : EnvironmentPoint in l,0≤width i := by
    filter_upwards [(environment_index_tendsto P).eventually pos] with i dp
    have un : 0≤u i := le_trans (sqrt_nonneg _) (le_max_left _ _)
    exact add_nonneg (add_nonneg un (div_nonneg Cn dp.le)) (one_div_nonneg.mpr (sqrt_nonneg _))
  have late := original_frozen_late_gap_vanishes c qmin L κ cp qp kp kq large pos lower upper ν μ atoms edge
    (fun n obs => observedCutBudget obs c (d n) (q n) B y)
  refine ⟨?_,?_,tol.2,?_⟩
  · simpa only [test,z,observedCutTest,cutCoordinate,observedCutBudget,prefix_observed_center_exact,q] using ref.1
  · simpa only [test,z,observedCutTest,cutCoordinate,observedCutBudget,prefix_observed_center_exact,q] using ref.2 width aperture non
  · dsimp only at late
    simpa only [observedCutMiddle,fin_closure_canonical] using late
end GTAll.ERCenter
