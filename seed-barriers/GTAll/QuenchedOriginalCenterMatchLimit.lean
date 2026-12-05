import GTAll.QuenchedOriginalCutApproximation
import GTAll.QuenchedOriginalCutPriceLimits
import GTAll.QuenchedTerminalRankPriceLimits
namespace GTAll.ERCenter
open Finset Set Filter Topology Real MeasureTheory GTAll.Marks GTAll.Service GTAll.Quenched GTAll.Clocks GTAll.GaussianLimit GTAll.Rows
open Classical
attribute [local irreducible] observedCutTerminal observedCutTest observedCutTolerance observedCutMiddle observedCutTail cutCoordinate
set_option maxHeartbeats 1200000

/-- The actual terminal probability at the observed-prefix cut converges
in environment probability to the Gaussian CDF, for every fixed real y. -/
theorem original_frozen_terminal_cut_limit {d : ℕ → ℝ} (c qmin L B κ : ℝ)
    (cp : 0<c) (qp : 0<qmin) (kp : 0<κ) (kq : κ<qmin)
    (large : 1+16*c/qmin<L/2) (Bp : 0<B) (largeB : 4<(B*qmin/2)*(1/(2*c))^2)
    (reach : 8*c*(L+1)≤B) (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0))
    (ν : ℕ → Measure ℕ) (μ : ℕ → Measure Bool) [∀ n,IsProbabilityMeasure (ν n)] [∀ n,IsProbabilityMeasure (μ n)]
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n ∧ qmin≤(ν n).real {2})
    (edge : ∀ᶠ n in atTop,(μ n).real {true}=d n/n) (y : ℝ) :
    Tendsto (fun i : EnvironmentPoint => observedCutTerminal i.2 c (d i.1) ((ν i.1).real {2}) B y (μ i.1) ⌈κ*i.1⌉₊)
      (environmentFilter (referenceEnvironmentLaw ν μ)) (𝓝 (standardCDF (y/sqrt c))) := by
  let env := referenceEnvironmentLaw ν μ
  let l := environmentFilter env
  let X := |y|+1
  let lo := 1/(2*c)/2
  let U := 1+2/c
  let g := 2/c
  let A := 1/lo+g*X/qmin
  let T₃ := 2/c^3
  let C := X*(1+g*(1/lo+U*B))+g^2*X^2/(2*qmin)+U^2/2
  have Cn : 0≤C := by dsimp only [C,X,lo,U,g]; positivity
  have lop : 0<lo := by dsimp only [lo]; positivity
  obtain ⟨n,an⟩ := atoms.exists
  have ku : κ≤1 := kq.le.trans (an.2.2.trans measureReal_le_one)
  have Ln : 0≤L := by linarith only [large,show 0≤16*c/qmin by positivity]
  have prices := observed_cut_prices_converge y C Cn cp qp kp kq large Bp largeB pos lower upper ν μ atoms edge
  have short := original_terminal_rank_prices_vanish A U B T₃ qmin lo c qp lop Bp pos lower upper
  have idx := environment_index_tendsto env
  have cost := (prices.2.2.2.add (short.1.comp idx)).add
    ((((short.2.1.comp idx).add prices.2.2.1).add (short.2.2.comp idx)).add prices.2.1)
  simp only [add_zero] at cost
  have approx := original_cut_terminal_approximation y cp qp kp ku Ln Bp largeB reach pos lower upper ν μ atoms edge
  apply prices.1.congr_dist
  apply squeeze_zero' (.of_forall fun _ => dist_nonneg) _ cost
  filter_upwards [approx] with e row
  rw [Real.dist_eq,abs_sub_comm]
  exact row

/-- Printed center matching on the actual joint graph and threshold law.
The four observed coefficients are projected, as specified by the paper. -/
theorem original_empirical_center_matches_integer_window {d : ℕ → ℝ} (c qmin L B κ : ℝ)
    (cp : 0<c) (qp : 0<qmin) (kp : 0<κ) (kq : κ<qmin)
    (large : 1+16*c/qmin<L/2) (Bp : 0<B) (largeB : 4<(B*qmin/2)*(1/(2*c))^2)
    (reach : 8*c*(L+1)≤B) (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0))
    (ν : ℕ → Measure ℕ) (μ : ℕ → Measure Bool) [∀ n,IsProbabilityMeasure (ν n)] [∀ n,IsProbabilityMeasure (μ n)]
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n ∧ qmin≤(ν n).real {2})
    (edge : ∀ᶠ n in atTop,(μ n).real {true}=d n/n) :
    let q n := (ν n).real {2}
    let w (n : ℕ) := sqrt (n/(q n*(d n)^3))
    let g n := thresholdCDF (ν n)
    let C (n : ℕ) := height n (d n/n) (g n) (firstGridMax (height n (d n/n) (g n)) (cutoff L n (d n)))
    let env := referenceEnvironmentLaw ν μ
    ∀ ε>0,Tendsto (fun n => (env n).real {z | ε≤|((selectedCenter (projectedCoefficients c (d n) (q n) ⟨n,z⟩) n (d n) B).1-C n)/w n|}) atTop (𝓝 0) := by
  apply original_center_matching_from_frozen_terminal c qmin L B κ cp qp kp kq large Bp largeB pos lower upper ν μ atoms edge
  exact original_frozen_terminal_cut_limit c qmin L B κ cp qp kp kq large Bp largeB reach pos lower upper ν μ atoms edge
end GTAll.ERCenter
