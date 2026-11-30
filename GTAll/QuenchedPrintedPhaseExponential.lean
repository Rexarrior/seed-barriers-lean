import GTAll.QuenchedPrintedOriginalPhaseLimit
import GTAll.QuenchedPrintedGaussianStrip
namespace GTAll.Quenched
open MeasureTheory Filter Finset Set Topology Real GTAll.Marks GTAll.SeedCoupling GTAll.ERCenter GTAll.Service GTAll.GaussianLimit GTAll.Revealment GTAll.Rows GTAll.Clocks GTAll.Energy ProbabilityTheory
open Classical
attribute [local instance] weakWordOrderSpace weakWordOrderDiscrete errorSeedSpace errorSeedDiscrete fourierExactMeas fourierExactDisc
attribute [local instance 2000] frozenFourierFinEq
attribute [local irreducible] seedObservableKernel originalPrintedScalar
/-- Equation (qc-phaseL2) with the explicit complex Gaussian phase and
the conditional law of the original shared-graph physical scalar. -/
theorem printed_shared_graph_phase_exponential {d : ℕ → ℝ} (c qmin L B κ x A J K₀ a₀ C₀ C_m t : ℝ) (ap : 0<a₀) (Cp : 0<C₀) (mp : 0<C_m) (largeA : 20<A) (Kp : B<K₀) (Jp : 3≤J)
    (small : a₀≤1/64) (smallc : c*a₀≤1/64) (cm : 1≤C_m) (chooseJ : 8*c≤qmin*(1/(2*c)/2)*(J-1)*B)
    (cp : 0<c) (qp : 0<qmin) (kp : 0<κ) (kq : κ<qmin)
    (large : 1+16*c/qmin<L/2) (Bp : 0<B) (largeB : 4<(B*qmin/2)*(1/(2*c))^2)
    (reach : 8*c*(L+1)≤B) (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0))
    (ν : ℕ → Measure ℕ) (μ : ℕ → Measure Bool) [∀ n,IsProbabilityMeasure (ν n)] [∀ n,IsProbabilityMeasure (μ n)]
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n ∧ qmin≤(ν n).real {2})
    (edge : ∀ᶠ n in atTop,(μ n).real {true}=d n/n)
    (ord scan : ∀ n,Equiv.Perm (Fin n))
    (walk : ∀ n,∀ r : Fin n → ℕ,∀ H : SimpleGraph (Ordinary r),H.ConnectedComponent → Fin n → Equiv.Perm (Fin n)) :
    let P := referenceEnvironmentLaw ν μ
    let q n := (ν n).real {2}
    let g n := thresholdCDF (ν n)
    let C (n : ℕ) := height n (d n/n) (g n) (firstGridMax (height n (d n/n) (g n)) (cutoff L n (d n)))
    let w (n : ℕ) := sqrt (n/(q n*(d n)^3))
    let b (n : ℕ) : Fin (n+1) := ⟨min ⌊C n+x*w n⌋₊ n,Nat.lt_succ_of_le (min_le_right _ _)⟩
    let Δ := 4*(A+1)/(c/2)^2
    let X n := originalPrintedScalar (b n).val (ord n) (scan n) (walk n) (d n) (q n) c B J K₀ Δ a₀ C₀ C_m
    let mx n := original_printed_scalar_measurable (b n).val (ord n) (scan n) (walk n) (d n) (q n) c B J K₀ Δ a₀ C₀ C_m
    let K n := seedObservableKernel (b n) (X n) (mx n)
    Tendsto (fun n => ∫ z,‖charFun (K n z) t-Complex.exp (-((c:ℂ)*(t:ℂ)^2/2))‖^2 ∂(P n).prod (clockProduct n)) atTop (𝓝 0) := by
  intro P q g C w b Δ X mx K
  rw [←printed_gaussian_characteristic cp t]
  exact printed_original_conditional_phase_l2 c qmin L B κ x A J K₀ a₀ C₀ C_m t ap Cp mp largeA Kp Jp
    small smallc cm chooseJ cp qp kp kq large Bp largeB reach pos lower upper ν μ atoms edge ord scan walk
end GTAll.Quenched
