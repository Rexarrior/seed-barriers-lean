import GTAll.QuenchedPrintedDisagreementPrices
import GTAll.QuenchedPrintedFullTapeTests
import GTAll.QuenchedPrintedQueueTolerance
import GTAll.QuenchedTerminalRankPriceLimits
import GTAll.QuenchedCutStripRates
namespace GTAll.ERCenter
open Finset Set Filter Topology Real MeasureTheory GTAll.Marks GTAll.Service GTAll.Quenched GTAll.Clocks GTAll.Revealment GTAll.Rows GTAll.GaussianLimit
open Classical
attribute [local instance 2000] minimumFinEq
attribute [local instance] errorSeedSpace errorSeedDiscrete
attribute [local irreducible] selectedCenter projectedCoefficients graphFromObservation closure frozenQueueStatistic earlyGraphSupremum fullTapeReferenceEvent fullTapeTerminalDisagreement
private theorem disagreement_nonnegative {n : ℕ} (z : ReferenceInput n) (k : Fin (n+1)) (d q c B : ℝ)
    (o : ∀ r : Fin n → ℕ,∀ H : SimpleGraph (Ordinary r),EarlyServiceOrders r H)
    (μ : Measure Bool) [IsProbabilityMeasure μ] (target : ℕ) :
    0≤printedTapeDisagreement z k d q c B o μ target := by
  unfold printedTapeDisagreement fullTapeTerminalDisagreement
  exact measureReal_nonneg
set_option maxHeartbeats 5200000

/-- On the same original seed, edges and unrestricted filled terminal tape,
the terminal indicator and signed reference indicator disagree with probability
tending to zero at the printed deterministic budget. Each row can have its
own nonnegative prescribed numerical durations. -/
theorem printed_terminal_and_full_word_sign_agree {d : ℕ → ℝ} {c qmin B L κ : ℝ} (y : ℝ)
    (cp : 0<c) (qp : 0<qmin) (kp : 0<κ) (kq : κ<qmin) (large : 1+16*c/qmin<L/2)
    (Bp : 0<B) (largeB : 4<(B*qmin/2)*(1/(2*c))^2) (reach : 8*c*(L+1)≤B)
    (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0))
    (ν : ℕ → Measure ℕ) (μ : ℕ → Measure Bool) [∀ n,IsProbabilityMeasure (ν n)] [∀ n,IsProbabilityMeasure (μ n)]
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n ∧ qmin≤(ν n).real {2})
    (edge : ∀ᶠ n in atTop,(μ n).real {true}=d n/n)
    (ord scan : ∀ n,Equiv.Perm (Fin n))
    (walk : ∀ n,∀ r : Fin n → ℕ,∀ H : SimpleGraph (Ordinary r),H.ConnectedComponent → Fin n → Equiv.Perm (Fin n))
    (delay : ∀ n,Fin n → ℝ) (delay0 : ∀ n v,0≤delay n v) :
    let l := environmentFilter (referenceEnvironmentLaw ν μ)
    let q n := (ν n).real {2}
    let g₀ n := thresholdCDF (ν n)
    let center (n : ℕ) := height n (d n/n) (g₀ n) (firstGridMax (height n (d n/n) (g₀ n)) (cutoff L n (d n)))
    let wn (n : ℕ) := sqrt (n/(q n*(d n)^3))
    let b (n : ℕ) : Fin (n+1) := ⟨min ⌊center n+y*wn n⌋₊ n,Nat.lt_succ_of_le (min_le_right _ _)⟩
    let o (n : ℕ) (r : Fin n → ℕ) (H : SimpleGraph (Ordinary r)) : EarlyServiceOrders r H :=
      ⟨delay n,ord n,scan n,walk n r H⟩
    Tendsto (fun i : EnvironmentPoint => printedTapeDisagreement i.2 (b i.1) (d i.1) (q i.1) c B (o i.1) (μ i.1) ⌈κ*i.1⌉₊) l (𝓝 0) := by
  intro l q g₀ center wn b o
  let P := referenceEnvironmentLaw ν μ
  let X := |y|+1
  let lo := 1/(2*c)/2
  let U := 1+2/c
  let g := 2/c
  let A := 1/lo+g*X/qmin
  let T₃ := 2/c^3
  let C := X*(1+g*(1/lo+U*B))+g^2*X^2/(2*qmin)+U^2/2
  have Cn : 0≤C := by dsimp only [C,X,lo,U,g]; positivity
  have lop : 0<lo := by dsimp only [lo]; positivity
  let u (i : EnvironmentPoint) := printedTapeTolerance i.2 (b i.1) (d i.1) (q i.1) B (o i.1)
  let tail (i : EnvironmentPoint) := printedTapeTail i.2 (b i.1) (d i.1) (q i.1) B (o i.1)
  let middle (i : EnvironmentPoint) := printedTapeMiddle i.2 (b i.1) (d i.1) L κ (μ i.1)
  let width (i : EnvironmentPoint) := u i+C/d i.1+1/sqrt (log i.1)
  have tol := printed_queue_tail_at_vanishing_tolerance c qmin L B κ y cp qp kp kq large Bp largeB reach pos lower upper ν μ atoms edge o
  have small : Tendsto u l (𝓝 0) := tol.1
  have smallTail : Tendsto tail l (𝓝 0) := tol.2
  have aperture := observed_reference_aperture_vanishes P (component_window_rates pos lower upper).1 C u small
  have non : ∀ᶠ i : EnvironmentPoint in l,0≤width i := by
    filter_upwards [(environment_index_tendsto P).eventually pos] with i dp
    have un : 0≤u i := le_trans (sqrt_nonneg _) (le_max_left _ _)
    exact add_nonneg (add_nonneg un (div_nonneg Cn dp.le)) (one_div_nonneg.mpr (sqrt_nonneg _))
  have ref := printed_full_tape_reference_sign_and_strip c qmin L B κ y 21 (by norm_num) cp qp kp kq large reach Bp largeB pos lower upper ν μ atoms edge ord scan walk (fun n _ _ _ => delay n)
  have strip := ref.2 width aperture non
  have late := original_frozen_late_gap_vanishes c qmin L κ cp qp kp kq large pos lower upper ν μ atoms edge (fun n _ => b n)
  have smallMid : Tendsto middle l (𝓝 0) := by
    dsimp only at late
    simpa only [middle,printedTapeMiddle,fin_closure_canonical] using late
  have ranks := original_terminal_rank_prices_vanish A U B T₃ qmin lo c qp lop Bp pos lower upper
  have idx := environment_index_tendsto P
  have cost := (smallMid.add (ranks.1.comp idx)).add
    ((((ranks.2.1.comp idx).add smallTail).add (ranks.2.2.comp idx)).add strip)
  simp only [add_zero] at cost
  have approx := printed_terminal_disagreement_prices y cp qp kp kq large Bp largeB reach pos lower upper ν μ atoms edge o (fun n _ _ => delay0 n)
  apply squeeze_zero' (.of_forall (fun i => disagreement_nonnegative i.2 (b i.1) (d i.1) (q i.1) c B (o i.1) (μ i.1) ⌈κ*i.1⌉₊)) _ cost
  exact approx
end GTAll.ERCenter
