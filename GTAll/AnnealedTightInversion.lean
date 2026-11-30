import GTAll.AnnealedPeriodicExtension
import Mathlib.MeasureTheory.Measure.Portmanteau

namespace GTAll.GaussianLimit
open MeasureTheory Filter Topology

/-- A tight sequence on the line is determined weakly by convergence of
its characteristic functions. The proof uses the compact-circle Fourier
approximation for every bounded continuous test, with both wraparound
errors charged to the displayed true tails. -/
theorem weak_limit_of_tight_characteristics (μ : ℕ → ProbabilityMeasure ℝ) (ν : ProbabilityMeasure ℝ)
    (chars : ∀ t,Tendsto (fun n => charFun (μ n : Measure ℝ) t) atTop (𝓝 (charFun (ν : Measure ℝ) t)))
    (tight : ∀ δ : ℝ,0<δ → ∃ R : ℝ,0<R ∧ (ν : Measure ℝ).real {x : ℝ | R< |x|}≤δ ∧
      ∀ᶠ n in atTop,(μ n : Measure ℝ).real {x : ℝ | R< |x|}≤δ) :
    Tendsto μ atTop (𝓝 ν) := by
  apply (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mpr
  intro f
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  let δ := ε/(8*(1+‖f‖))
  have dp : 0<δ := by dsimp only [δ]; positivity
  obtain ⟨R,rp,target,seq⟩ := tight δ dp
  letI : Fact (0<4*R) := ⟨by positivity⟩
  obtain ⟨g,bound,agree⟩ := periodic_extension rp f
  have test := periodic_test_limit (fun n => (μ n : Measure ℝ)) (ν : Measure ℝ) chars g
  have middle := Metric.tendsto_nhds.mp test (ε/4) (by positivity)
  have small : 2*‖f‖*δ≤ε/4 := by
    dsimp only [δ]
    have den : 0<8*(1+‖f‖) := by positivity
    rw [←mul_div_assoc]
    apply (div_le_iff₀ den).mpr
    nlinarith only [ep.le]
  have v := (periodic_integral_tail (ν : Measure ℝ) f g bound agree).trans
    ((mul_le_mul_of_nonneg_left target (by positivity)).trans small)
  filter_upwards [seq,middle] with n tail m
  have u := (periodic_integral_tail (μ n : Measure ℝ) f g bound agree).trans
    ((mul_le_mul_of_nonneg_left tail (by positivity)).trans small)
  have z := dist_triangle (∫ x,f x ∂(μ n : Measure ℝ)) (periodicAverage (ν : Measure ℝ) g) (∫ x,f x ∂(ν : Measure ℝ))
  have y := dist_triangle (∫ x,f x ∂(μ n : Measure ℝ)) (periodicAverage (μ n : Measure ℝ) g) (periodicAverage (ν : Measure ℝ) g)
  rw [dist_comm (∫ x,f x ∂(ν : Measure ℝ)) _] at v
  linarith only [u,m,v,z,y,ep]

end GTAll.GaussianLimit
