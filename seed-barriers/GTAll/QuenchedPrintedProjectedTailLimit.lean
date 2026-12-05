import GTAll.QuenchedPrintedUnrestrictedTailLimit
import GTAll.QuenchedProjectedClockTail
import GTAll.QuenchedClockGateIntegration
import GTAll.QueueCutoffAdmission
namespace GTAll.Service
open Finset Set MeasureTheory Filter Topology Real GTAll.Quenched GTAll.Marks GTAll.ERCenter GTAll.Rows GTAll.Revealment GTAll.Clocks
open Classical
attribute [local instance 2000] originalPhaseBridgeFinEq
attribute [local instance] fourierExactMeas fourierExactDisc errorSeedSpace errorSeedDiscrete
attribute [local irreducible] unrestrictedSeedTail selectedCenter projectedCoefficients manuscriptDeadlineMask graphModel graphInitial graphWalk
set_option maxHeartbeats 2200000

/-- Cost of the actual projected sign comparison on the original exponential clocks. -/
theorem printed_projected_clock_tail_vanishes {d : ℕ → ℝ} {qmin c L κ B J K₀ a₀ C₀ C_m : ℝ} (x : ℝ)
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
    let u (n : ℕ) := sqrt (1/log n+log n/d n)
    let F (n : ℕ) (e : ReferenceInput n) := projectedClockScalarTail e (b n) (μ n) (ord n) (scan n) (walk n)
      (d n) (q n) c B J K₀ Δ a₀ C₀ C_m (u n)
    Tendsto (fun n => ∫ ω,∫ e,F n e ω ∂P n ∂clockProduct n) atTop (𝓝 0) := by
  intro P q g center w k b Δ u F
  let H (i : EnvironmentPoint) := (graph i.2.2).induce {v | i.2.1 v=1}
  let θ (i : EnvironmentPoint) := selectedCenter (projectedCoefficients c (d i.1) (q i.1) i) i.1 (d i.1) B
  let σ (n : ℕ) := fixedSeedLaw (show k n≤n from min_le_right _ _)
  let T (i : EnvironmentPoint) (S : ExactSeeds i.1 (k i.1)) := if hp : d i.1/i.1<1 then
    unrestrictedSeedTail i.2.1 (H i) S (ord i.1) (scan i.1) (walk i.1 i.2.1 (H i)) (d i.1) (q i.1) c B J K₀ Δ a₀ C₀ C_m
      (θ i).1 (θ i).2 (u i.1) hp else 0
  let Y n (e : ReferenceInput n) := ∫ S,T ⟨n,e⟩ S ∂σ n
  let good (i : EnvironmentPoint) := projectedCoefficients c (d i.1) (q i.1) i=empiricalCoefficients i
  have co (n : ℕ) (e : ReferenceInput n) := projected_clock_tail_disintegration e (b n) (μ n) (ord n) (scan n) (walk n)
    (d n) (q n) c B J K₀ Δ a₀ C₀ C_m (u n)
  have gate : ∀ᶠ i in environmentFilter P,good i :=
    (actual_coefficients_in_band cp qp pos lower upper ν μ (atoms.mono fun _ h => h.2.1) edge (atoms.mono fun _ h => h.2.2)).mono fun _ h => h.2
  have range n (e : ReferenceInput n) S : T ⟨n,e⟩ S∈Icc (0:ℝ) 1 := by
    dsimp only [T]; split
    · exact unrestricted_seed_tail_range ..
    · exact ⟨le_rfl,zero_le_one⟩
  haveI (n : ℕ) : IsProbabilityMeasure (σ n) := by dsimp only [σ,fixedSeedLaw]; infer_instance
  have yr n e : Y n e∈Icc (0:ℝ) 1 := ⟨integral_nonneg (fun S => (range n e S).1),
    (integral_mono Integrable.of_finite (integrable_const (1:ℝ)) (fun S => (range n e S).2)).trans_eq (by simp)⟩
  apply clock_integral_through_observation_gate P clockProduct F Y good (fun n e => (co n e).1) (fun n e => (co n e).2.1) yr gate
  · filter_upwards [rounded_early_cutoff (le_refl (0:ℝ)) pos lower upper,edge] with n h a e ok
    have hp : d n/n<1 := h.2.2.1
    simpa only [F,Y,T,dif_pos hp] using (co n e).2.2 hp a ok
  · exact printed_unrestricted_scalar_tail_vanishes x cp qp kp kq large reach Bp Jp Kp ap small smallc Cp cm largeB chooseJ pos lower upper ν μ atoms edge ord scan walk
end GTAll.Service
