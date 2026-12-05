import GTAll.QuenchedPrintedTrueTrialSign
import GTAll.QuenchedPrintedPhaseExponential
import GTAll.QuenchedOriginalWindowCriterion
import GTAll.QuenchedOriginalPairTerminal
import GTAll.QuenchedWindowAuxiliaryConstants
namespace GTAll.ERCenter
open Set Finset Filter Topology MeasureTheory Real GTAll.Quenched GTAll.Service GTAll.GaussianLimit GTAll.Marks GTAll.Clocks GTAll.Rows ProbabilityTheory
open Classical
attribute [local instance] errorSeedSpace errorSeedDiscrete
attribute [local irreducible] seedObservableKernel conditionalTerminal originalPrintedScalar GTAll.closure graph graphOfPairs cutoff firstGridMax height thresholdCDF standardCDF
set_option maxHeartbeats 2100000

/-- Conditional independent-edge window on exactly the original unordered
pairs and iid thresholds. Only the uniform exact-size private seeds are
averaged in the conditional probability. The deterministic legal budget
is eventually exactly the integer printed in the manuscript. -/
theorem original_conditional_independent_edge_window (c qmin : ℝ) (cp : 0<c) (qp : 0<qmin) :
    ∃ Lmin : ℝ,∀ L>Lmin,∀ {d : ℕ → ℝ} (κ x : ℝ),0<κ → κ<qmin →
    (∀ᶠ n in atTop,0<d n) →
    Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0) →
    Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0) →
    ∀ (ν : ℕ → Measure ℕ) (μ : ℕ → Measure Bool) [∀ n,IsProbabilityMeasure (ν n)] [∀ n,IsProbabilityMeasure (μ n)],
    (∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n ∧ qmin≤(ν n).real {2}) →
    (∀ᶠ n in atTop,(μ n).real {true}=d n/n) →
    let q n := (ν n).real {2}
    let g n := thresholdCDF (ν n)
    let C (n : ℕ) := height n (d n/n) (g n) (firstGridMax (height n (d n/n) (g n)) (cutoff L n (d n)))
    let w (n : ℕ) := sqrt (n/(q n*(d n)^3))
    let a (n : ℕ) : Fin (n+1) := ⟨min ⌊C n+x*w n⌋₊ n,Nat.lt_succ_of_le (min_le_right _ _)⟩
    let P n := (Measure.pi (fun _ : Fin n => ν n)).prod (Measure.pi (fun _ : PairIndex (Fin n) => μ n))
    (∀ᶠ n in atTop,(a n).val=⌊C n+x*w n⌋₊) ∧
      Tendsto (fun n => ∫ z,(conditionalTerminal (a n) ⌈κ*n⌉₊ (graphOfPairs z.2) z.1-standardCDF (x/sqrt c))^2 ∂P n) atTop (𝓝 0) := by
  refine ⟨2*(1+16*c/qmin),?_⟩
  intro L l d κ x kp kq pos lower upper ν μ _ _ atoms edge q g C w a P
  have large : 1+16*c/qmin<L/2 := by linarith only [l]
  have ll : 1+16*c/qmin<L := by linarith only [large,show 0≤16*c/qmin by positivity]
  refine ⟨(printed_annealed_budget_coordinate x cp qp ll pos lower upper ν atoms).1,?_⟩
  obtain ⟨B,K₀,J,a₀,Bp,reach,largeB,Kp,Jp,chooseJ,ap,small,smallc⟩ := choose_original_quenched_constants cp qp large
  let ord (n : ℕ) : Equiv.Perm (Fin n) := Equiv.refl _
  let walk (n : ℕ) (r : Fin n → ℕ) (H : SimpleGraph (Ordinary r)) (_ : H.ConnectedComponent) (_ : Fin n) := ord n
  let Δ := 4*((21:ℝ)+1)/(c/2)^2
  let F n := originalPrintedScalar (a n).val (ord n) (ord n) (walk n) (d n) (q n) c B J K₀ Δ a₀ 1 1
  let fm n := original_printed_scalar_measurable (a n).val (ord n) (ord n) (walk n) (d n) (q n) c B J K₀ Δ a₀ 1 1
  let normal : ProbabilityMeasure ℝ := ⟨gaussianReal 0 ⟨c,cp.le⟩,inferInstance⟩
  have ac := gaussianReal_absolutelyContinuous (0:ℝ) (show (⟨c,cp.le⟩:NNReal)≠0 from fun h => cp.ne' (congrArg NNReal.toReal h))
  have nul : (normal : Measure ℝ) {-x}=0 := ac (measure_singleton (-x))
  have wall : (normal : Measure ℝ) (frontier (Ioi (-x)))=0 := by rw [frontier_Ioi]; exact nul
  have val : (normal : Measure ℝ).real (Ioi (-x))=standardCDF (x/sqrt c) :=
    (measureReal_congr (Ioi_ae_eq_Ici' nul)).trans (centered_gaussian_tail cp x)
  have phase (t : ℝ) := printed_original_conditional_phase_l2 c qmin L B κ x 21 J K₀ a₀ 1 1 t ap zero_lt_one zero_lt_one
    (by norm_num) Kp Jp small smallc le_rfl chooseJ cp qp kp kq large Bp largeB reach pos lower upper ν μ atoms edge ord ord walk
  have sign := printed_true_terminal_and_scalar_sign_agree x cp qp kp kq large reach Bp Jp Kp ap small smallc zero_lt_one le_rfl
    largeB chooseJ pos lower upper ν μ atoms edge ord ord walk
  have terminal := original_terminal_from_shared_observable a (fun n => ⌈κ*n⌉₊) ν μ clockProduct F fm normal (Ioi (-x)) measurableSet_Ioi wall
  dsimp only at terminal
  have core := terminal (fun t => phase t) (by
    dsimp only at sign
    simpa only [fin_closure_canonical] using sign)
  rw [val] at core
  apply core.congr
  intro n
  exact actual_conditional_pair_mse (a n) ⌈κ*n⌉₊ (standardCDF (x/sqrt c)) (ν n) (μ n)
end GTAll.ERCenter
