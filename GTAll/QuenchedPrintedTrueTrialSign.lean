import GTAll.QuenchedOriginalTrialThreePrices
import GTAll.QuenchedPrintedProjectedTailLimit
import GTAll.QuenchedPrintedTerminalClockMean
import GTAll.QuenchedPrintedClockStrip
namespace GTAll.Service
open Finset Set MeasureTheory Filter Topology Real GTAll.Quenched GTAll.Marks GTAll.ERCenter GTAll.Rows GTAll.Revealment GTAll.Clocks
open Classical
open scoped symmDiff
attribute [local instance 2000] originalPhaseBridgeFinEq
attribute [local instance] fourierExactMeas fourierExactDisc errorSeedSpace errorSeedDiscrete
attribute [local irreducible] unrestrictedSeedTail selectedCenter projectedCoefficients manuscriptDeadlineMask graphModel graphInitial graphWalk
set_option maxHeartbeats 2200000

/-- On the very same trial the actual original passage indicator differs from the strict sign of the normalized masked deadline field with probability tending to zero. -/
theorem printed_true_terminal_and_scalar_sign_agree {d : ℕ → ℝ} {qmin c L κ B J K₀ a₀ C₀ C_m : ℝ} (x : ℝ)
    (cp : 0<c) (qp : 0<qmin) (kp : 0<κ) (kq : κ<qmin)
    (large : 1+16*c/qmin<L/2) (reach : 8*c*(L+1)≤B) (Bp : 0<B) (Jp : 3≤J) (Kp : B<K₀)
    (ap : 0<a₀) (small : a₀≤1/64) (smallc : c*a₀≤1/64) (Cp : 0<C₀) (cm : 1≤C_m)
    (largeB : 4<(B*qmin/2)*(1/(2*c))^2) (chooseJ : 8*c≤qmin*(1/(2*c)/2)*(J-1)*B)
    (pos : ∀ᶠ n in atTop,0<d n)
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
    let center (n : ℕ) := height n (d n/n) (g n) (firstGridMax (height n (d n/n) (g n)) (cutoff L n (d n)))
    let w (n : ℕ) := sqrt (n/(q n*(d n)^3))
    let k n := min ⌊center n+x*w n⌋₊ n
    let b (n : ℕ) : Fin (n+1) := ⟨k n,Nat.lt_succ_of_le (min_le_right _ _)⟩
    let Δ := 4*((21:ℝ)+1)/(c/2)^2
    let X n := originalPrintedScalar (b n).val (ord n) (scan n) (walk n) (d n) (q n) c B J K₀ Δ a₀ C₀ C_m
    let η := clockProduct
    let σ n := seeds (V:=Fin n) (b n).val (by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ (b n).isLt)
    let T n := {z : (ReferenceInput n × (Fin n → ℝ)) × Finset (Fin n) | ⌈κ*n⌉₊≤(closure (graph z.1.1.2) z.1.1.1 z.2).card}
    Tendsto (fun n => (((P n).prod (η n)).prod (σ n)).real (T n ∆ ((X n) ⁻¹' Ioi (-x)))) atTop (𝓝 0) := by
  intro P q g center w k b Δ X η σ T
  let u (n : ℕ) := sqrt (1/log n+log n/d n)
  let tol := explicit_scalar_bridge_tolerance pos lower upper
  have term := printed_terminal_reference_disagreement_under_actual_clocks x cp qp kp kq large Bp largeB reach pos lower upper ν μ atoms edge ord scan walk
  have scalar := printed_projected_clock_tail_vanishes x cp qp kp kq large reach Bp Jp Kp ap small smallc Cp cm largeB chooseJ pos lower upper ν μ atoms edge ord scan walk
  have strip := printed_reference_strip_under_actual_clocks x cp qp kp kq large Bp largeB reach pos lower upper ν μ atoms edge ord scan walk u tol.1 (tol.2.1.mono fun _ h => h.le)
  have lim := (term.add scalar).add strip
  simp only [add_zero] at lim
  apply squeeze_zero' (.of_forall (fun n => measureReal_nonneg)) _ lim
  filter_upwards [atoms] with n a
  have zero : ν n {0}=0 := (ENNReal.toReal_eq_zero_iff _).mp a.1 |>.resolve_right (measure_ne_top _ _)
  have supp : ∀ᵐ j ∂ν n,0<j := ae_iff_of_countable.mpr fun j hj => Nat.pos_of_ne_zero (fun eq => hj (eq ▸ zero))
  exact original_trial_three_integrated_prices (b n) ⌈κ*n⌉₊ x (ν n) (μ n) supp (ord n) (scan n) (walk n) (d n) (q n) c B J K₀ Δ a₀ C₀ C_m (u n)
end GTAll.Service
