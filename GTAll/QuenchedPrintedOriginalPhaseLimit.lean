import GTAll.QuenchedPrintedKernelMSE
import GTAll.QuenchedObservedPhaseAssembly
import GTAll.QuenchedPhysicalPhaseRanges
import GTAll.QuenchedPrintedMaskedReferencePhase
import GTAll.QuenchedOriginalPhaseCostLimit
import GTAll.QuenchedAveragedOriginalVariance
import GTAll.QueueCutoffAdmission
namespace GTAll.Quenched
open MeasureTheory Filter Finset Set Topology Real GTAll.Marks GTAll.SeedCoupling GTAll.ERCenter GTAll.Service GTAll.GaussianLimit GTAll.Revealment GTAll.Rows GTAll.Clocks GTAll.Energy ProbabilityTheory
open Classical
attribute [local instance] weakWordOrderSpace weakWordOrderDiscrete errorSeedSpace errorSeedDiscrete fourierExactMeas fourierExactDisc
attribute [local instance 2000] frozenFourierFinEq
attribute [local irreducible] seedObservableKernel wordReferenceLaw selectedCenter projectedCoefficients frozenPhaseVariance observedBridgeCosts
set_option maxHeartbeats 2300000

/-- The printed phase L² convergence at each real frequency. Thresholds,
the actual shared graph, the original continuous clocks and the private exact
seed law are inside the statement. -/
theorem printed_original_conditional_phase_l2 {d : ℕ → ℝ} (c qmin L B κ x A J K₀ a₀ C₀ C_m t : ℝ) (ap : 0<a₀) (Cp : 0<C₀) (mp : 0<C_m) (largeA : 20<A) (Kp : B<K₀) (Jp : 3≤J)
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
    let normal : ProbabilityMeasure ℝ := ⟨gaussianReal 0 ⟨c,cp.le⟩,inferInstance⟩
    Tendsto (fun n => ∫ z,‖charFun (K n z) t-charFun (normal : Measure ℝ) t‖^2 ∂(P n).prod (clockProduct n)) atTop (𝓝 0) := by
  intro P q g C w b Δ X mx K normal
  let γ := charFun (normal : Measure ℝ) t
  let H (i : EnvironmentPoint) := (graph i.2.2).induce {j | i.2.1 j=1}
  let θ (i : EnvironmentPoint) := selectedCenter (projectedCoefficients c (d i.1) (q i.1) i) i.1 (d i.1) B
  let budget (n : ℕ) (r : Fin n → ℕ) (_ : SimpleGraph (Ordinary r)) := (b n).val
  let good (i : EnvironmentPoint) := projectedCoefficients c (d i.1) (q i.1) i=empiricalCoefficients i
  let S (i : EnvironmentPoint) := observedPhysicalPhaseError (b i.1) i.2 (μ i.1) (ord i.1) (scan i.1) (walk i.1)
    (d i.1) (q i.1) c B J K₀ Δ a₀ C₀ C_m t γ
  let V (i : EnvironmentPoint) := (fun (G : SimpleGraph (Ordinary i.2.1)) =>
    frozenPhaseVariance (Nat.le_of_lt_succ (b i.1).isLt) i.2.1 G (ord i.1) (scan i.1) (walk i.1 i.2.1 G)
      (d i.1) (q i.1) c B J K₀ Δ a₀ C₀ C_m (θ i).1 (θ i).2 t) (H i)
  let cost (i : EnvironmentPoint) := if h : d i.1/i.1<1 then
    (observedBridgeCosts i.2 (budget i.1) (fun _ _ => Nat.le_of_lt_succ (b i.1).isLt) (ord i.1) (scan i.1) (walk i.1)
      c (d i.1) (q i.1) A B J K₀ a₀ C₀ C_m t 1 h).1 else 0
  let R (i : EnvironmentPoint) := ‖observedProjectedReferenceMean (b i.1) i.2 (μ i.1) (ord i.1) (scan i.1) (walk i.1)
    (d i.1) (q i.1) c B K₀ Δ a₀ C₀ C_m t-γ‖^2
  have Ap : 0<A := lt_trans (by norm_num : (0:ℝ)<20) largeA
  have Dp : 0<Δ := by dsimp only [Δ]; positivity
  have gb : ‖γ‖≤1 := norm_charFun_le_one ..
  have rr (i : EnvironmentPoint) := observed_physical_mean_square_ranges (b i.1) i.2 (μ i.1) (ord i.1) (scan i.1) (walk i.1)
    (d i.1) (q i.1) c B J K₀ Δ a₀ C₀ C_m t γ gb
  have co := original_phase_bridge_cost_vanishes (C₀:=C₀) qp cp Bp Jp Kp Ap small smallc cm largeB chooseJ pos lower upper
    ν μ (atoms.mono fun _ h => ⟨h.1,h.2.2⟩) budget (fun n _ _ => Nat.le_of_lt_succ (b n).isLt) ord scan walk t
  have proj : ∀ᶠ i in environmentFilter P,good i :=
    (actual_coefficients_in_band cp qp pos lower upper ν μ (atoms.mono fun _ h => h.2.1) edge (atoms.mono fun _ h => h.2.2)).mono fun _ h => h.2
  have ref := printed_masked_reference_phase_l2 c qmin L B κ x A K₀ a₀ C₀ C_m t ap Cp mp largeA Kp.le cp qp kp kq
    large Bp largeB reach pos lower upper ν μ atoms edge ord scan walk
  have ref0 : Tendsto (fun n => ∫ e,R ⟨n,e⟩ ∂P n) atTop (𝓝 0) := by
    dsimp only at ref
    simpa only [R,observedProjectedReferenceMean,γ,b,Δ,q,C,w,g,P,normal,graph_walk_canonical,
      graph_initial_canonical,deadline_mask_canonical,decide_eq_true_eq] using ref
  have vari (ε : ℝ) (ep : 0<ε) : ∀ᶠ n in atTop,Integrable (fun e => V ⟨n,e⟩) (P n) ∧ (∫ e,V ⟨n,e⟩ ∂P n)≤ε := by
    filter_upwards [averaged_original_graph_variance_small (C₀:=C₀) qp cp Bp Jp Kp Dp small smallc cm
      largeB chooseJ pos lower upper t ε ep,atoms] with n row atms
    have zero : ν n {0}=0 := (ENNReal.toReal_eq_zero_iff _).mp atms.1 |>.resolve_right (measure_ne_top _ _)
    have poslab : ∀ᵐ a ∂ν n,0<a := ae_iff_of_countable.mpr fun v hv => Nat.pos_of_ne_zero (fun he => hv (he ▸ zero))
    exact row ν μ poslab atms.2.2 (budget n) (fun _ _ => Nat.le_of_lt_succ (b n).isLt) (ord n) (scan n) (walk n)
  have edgeRange := rounded_early_cutoff (le_refl (0:ℝ)) pos lower upper
  have nn : ∀ᶠ n in atTop,∀ e : ReferenceInput n,0≤V ⟨n,e⟩ ∧ 0≤cost ⟨n,e⟩ ∧ 0≤R ⟨n,e⟩ := by
    filter_upwards [edgeRange] with n row e
    refine ⟨?_,(co.1 ⟨n,e⟩).1,sq_nonneg _⟩
    have np : 0<(n:ℝ) := by exact_mod_cast row.1
    have pp := div_pos (zero_lt_one.trans_le row.2.1) np
    dsimp only [V]
    unfold frozenPhaseVariance
    apply integral_nonneg
    intro ω
    apply sum_nonneg
    intro z _
    exact mul_nonneg (mass_nonnegative _ (fun _ => ⟨pp,row.2.2.1⟩) z) (sq_nonneg _)
  have int {n : ℕ} (F : ReferenceInput n → ℝ) (bnd : ∀ e,F e∈Icc (0:ℝ) 4) : Integrable F (P n) :=
    (integrable_const (4:ℝ)).mono' (measurable_of_countable _).aestronglyMeasurable
      (.of_forall fun e => (Real.norm_of_nonneg (bnd e).1).le.trans (bnd e).2)
  have assemble := phase_error_integral_on_observed_gate P S V cost R good proj (fun i => (rr i).1) nn
    ((vari 1 zero_lt_one).mono (fun n h => ⟨h.1,int _ (fun e => co.1 ⟨n,e⟩),int _ (fun e => ⟨sq_nonneg _,(rr ⟨n,e⟩).2⟩)⟩))
  have rows : ∀ᶠ n in atTop,∀ e : ReferenceInput n,good ⟨n,e⟩ → S ⟨n,e⟩≤V ⟨n,e⟩+(2*cost ⟨n,e⟩+2*R ⟨n,e⟩) := by
    filter_upwards [edgeRange,edge] with n range atom e ok
    have np : 0<(n:ℝ) := by exact_mod_cast range.1
    have pp := div_pos (zero_lt_one.trans_le range.2.1) np
    have row := observed_physical_phase_error_prices (b n) e (μ n) (ord n) (scan n) (walk n) (d n) (q n) c B J K₀ A a₀ C₀ C_m t γ pp range.2.2.1 atom ok
    simpa only [cost,dif_pos range.2.2.1] using row
  have lim := assemble rows (fun ε ep => (vari ε ep).mono fun _ h => h.2) co.2 ref0
  apply lim.congr'
  apply Eventually.of_forall
  intro n
  simpa only [S,observedPhysicalPhaseError,K,X,mx,P,referenceEnvironmentLaw,γ] using (printed_kernel_mse_equals_frozen (b n) (ν n) (μ n) (ord n) (scan n) (walk n) (d n) (q n) c B J K₀ Δ a₀ C₀ C_m t γ).symm
end GTAll.Quenched
