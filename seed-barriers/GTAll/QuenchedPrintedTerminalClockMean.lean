import GTAll.QuenchedPrintedTerminalSign
import GTAll.QuenchedUniformPrintedQueue
import GTAll.OriginalNormalizedPhase
namespace GTAll.ERCenter
open Finset Set Filter Topology Real MeasureTheory GTAll.Marks GTAll.Service GTAll.Quenched GTAll.Clocks GTAll.Revealment GTAll.Rows
open Classical
attribute [local instance 2000] minimumFinEq
attribute [local instance] errorSeedSpace errorSeedDiscrete
set_option maxHeartbeats 2000000

/-- Actual independent exponential clock vectors may now be sampled after the
same-trial terminal comparison; uniformity follows from all nonnegative
clock sequences and carries the observation and full tape with it. -/
theorem printed_terminal_reference_disagreement_under_actual_clocks {d : ℕ → ℝ} {c qmin B L κ : ℝ} (y : ℝ)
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
    :
    let P := referenceEnvironmentLaw ν μ
    let q n := (ν n).real {2}
    let g₀ n := thresholdCDF (ν n)
    let center (n : ℕ) := height n (d n/n) (g₀ n) (firstGridMax (height n (d n/n) (g₀ n)) (cutoff L n (d n)))
    let wn (n : ℕ) := sqrt (n/(q n*(d n)^3))
    let b (n : ℕ) : Fin (n+1) := ⟨min ⌊center n+y*wn n⌋₊ n,Nat.lt_succ_of_le (min_le_right _ _)⟩
    let o (n : ℕ) (ω : Fin n → ℝ) (r : Fin n → ℕ) (H : SimpleGraph (Ordinary r)) : EarlyServiceOrders r H :=
      ⟨ω,ord n,scan n,walk n r H⟩
    let X (n : ℕ) (ω : Fin n → ℝ) (e : ReferenceInput n) :=
      printedTapeDisagreement e (b n) (d n) (q n) c B (o n ω) (μ n) ⌈κ*n⌉₊
    Tendsto (fun n => ∫ ω,∫ e,X n ω e ∂P n ∂clockProduct n) atTop (𝓝 0) := by
  intro P q g₀ center wn b o X
  let Ω n := {ω : Fin n → ℝ // ∀ v,0≤ω v}
  letI (n : ℕ) : Nonempty (Ω n) := ⟨⟨fun _ => 0,fun _ => le_rfl⟩⟩
  have range n ω e : X n ω e∈Icc (0:ℝ) 1 := by
    dsimp only [X,printedTapeDisagreement,fullTapeTerminalDisagreement]
    exact ⟨measureReal_nonneg,measureReal_le_one⟩
  have uniform := uniform_upper_bound_from_all_selections (Ω:=Ω) (fun n (ω : Ω n) => ∫ e,X n ω.val e ∂P n) (by
    intro u
    let F (i : EnvironmentPoint) := X i.1 (u i.1).val i.2
    have lim := printed_terminal_and_full_word_sign_agree y cp qp kp kq large Bp largeB reach pos lower upper ν μ atoms edge
      ord scan walk (fun n => (u n).val) (fun n => (u n).property)
    exact bounded_environment_mean_vanishes P F 1 (fun _ => measurable_of_countable _) (fun i => range i.1 _ i.2) lim)
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  filter_upwards [uniform (ε/2) (half_pos ep)] with n small
  have bound : ∀ᵐ ω ∂clockProduct n,(∫ e,X n ω e ∂P n)≤ε/2 :=
    (clocks_positive n).mono fun ω ok => (small ⟨ω,fun i => (ok i).le⟩).le
  have nn : 0 ≤ ∫ ω,∫ e,X n ω e ∂P n ∂clockProduct n := integral_nonneg (μ:=clockProduct n) (fun ω => integral_nonneg (μ:=P n) (fun e => (range n ω e).1))
  rw [Real.dist_eq,sub_zero,abs_of_nonneg nn]
  by_cases i : Integrable (fun ω => ∫ e,X n ω e ∂P n) (clockProduct n)
  · exact ((integral_mono_ae i (integrable_const _) bound).trans_eq (by simp)).trans_lt (half_lt_self ep)
  · simpa only [integral_undef i] using ep
end GTAll.ERCenter
