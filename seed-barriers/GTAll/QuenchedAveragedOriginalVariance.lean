import GTAll.QuenchedFrozenVarianceSmall
import GTAll.OriginalAveragedEnergy
namespace GTAll.Service
open Finset MeasureTheory Filter Topology Real GTAll.Quenched GTAll.Clocks GTAll.Revealment GTAll.Marks
open Classical
local instance (priority := 2000) averagedVarianceFinEq {n : ℕ} : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq
set_option maxHeartbeats 800000
attribute [local irreducible] frozenPhaseVariance selectedCenter projectedCoefficients manuscriptDeadlineMask

/-- The variance term in the physical two-trial theorem goes to zero on
the original observed-environment law, uniformly even in the choice of
an environment-measurable exact seed budget. The outer expectation
averages the variance conditional on numerical durations. -/
theorem averaged_original_graph_variance_small {d : ℕ → ℝ} {qmin c B J K₀ C_A a₀ C₀ C_m : ℝ}
    (qp : 0<qmin) (cp : 0<c) (Bp : 0<B) (Jp : 3≤J) (Kp : B<K₀) (Dp : 0<C_A)
    (small : a₀≤1/64) (smallc : c*a₀≤1/64) (cm : 1≤C_m)
    (largeB : 4<(B*qmin/2)*(1/(2*c))^2) (chooseJ : 8*c≤qmin*(1/(2*c)/2)*(J-1)*B)
    (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0)) (t : ℝ) :
    ∀ ε : ℝ,0<ε → ∀ᶠ n : ℕ in atTop,
    ∀ (ν : ℕ → Measure ℕ) [∀ l,IsProbabilityMeasure (ν l)] (μ : ℕ → Measure Bool) [∀ l,IsProbabilityMeasure (μ l)],
    (∀ᵐ v ∂ν n,0<v) → qmin≤(ν n).real {2} →
    ∀ (budget : ∀ r : Fin n → ℕ,SimpleGraph (Ordinary r) → ℕ) (kn : ∀ r H,budget r H≤n)
      (ord scan : Equiv.Perm (Fin n)) (walk : ∀ r : Fin n → ℕ,∀ H : SimpleGraph (Ordinary r),
        H.ConnectedComponent → Fin n → Equiv.Perm (Fin n)),
    let q := (ν n).real {2}
    let P := referenceEnvironmentLaw ν μ n
    let V (z : ReferenceInput n) := (fun (H : SimpleGraph (Ordinary z.1)) =>
      let θ := selectedCenter (projectedCoefficients c (d n) q ⟨n,z⟩) n (d n) B
      frozenPhaseVariance (kn z.1 H) z.1 H ord scan (walk z.1 H) (d n) q c B J K₀ C_A a₀ C₀ C_m θ.1 θ.2 t)
        ((graph z.2).induce {v | z.1 v=1})
    Integrable V P ∧ (∫ z,V z ∂P)≤ε := by
  intro ε ep
  have smallV := frozen_original_variance_small (C₀:=C₀) qp cp Bp Jp Kp Dp small smallc cm
    largeB chooseJ pos lower upper t ε ep
  have centers := actual_passing_selected_center cp qp Bp largeB pos lower upper
  have rate := (deadline_mask_small_terms 0 pos lower upper).2 1 (by decide)
  simp only [pow_zero,pow_one,mul_one] at rate
  filter_upwards [smallV,centers,pos,eventually_gt_atTop (0:ℕ),rate.eventually (gt_mem_nhds zero_lt_one)] with n uniform exactCenter dp nz smallEdge
  intro ν _ μ _ support qminBound budget kn ord scan walk q P V
  let R := Measure.pi (fun _ : Fin n => ν n)
  let U := Measure.pi (fun _ : Address n (Fin n) => μ n)
  have labels : ∀ᵐ z ∂P,∀ v,0<z.1 v := by
    have r : ∀ᵐ x ∂R,∀ v,0<x v := ae_all_iff.mpr (fun v => (coordinate_law (fun _ : Fin n => ν n) v).quasiMeasurePreserving.ae support)
    exact (Measure.quasiMeasurePreserving_fst (μ:=R) (ν:=U)).ae r
  have rp : 0<d n/n := div_pos dp (by exact_mod_cast nz)
  have cost : ∀ᵐ z ∂P,V z≤ε := by
    filter_upwards [labels] with z rv
    let H := (graph z.2).induce {v | z.1 v=1}
    let e : EnvironmentPoint := ⟨n,z⟩
    let θ := selectedCenter (projectedCoefficients c (d n) q e) n (d n) B
    have bound := uniform q ⟨qminBound,measureReal_le_one⟩ (budget z.1 H) (kn _ _) z.1 rv H ord scan (walk z.1 H) θ.1 θ.2
    apply le_of_lt
    apply bound
    rintro ⟨S,pass⟩
    exact exactCenter q ⟨qminBound,measureReal_le_one⟩ C_A a₀ C₀ C_m _ z z.1 H rfl rfl (fun _ => rfl) rv S ord scan (walk z.1 H) pass
  have non (z) : 0≤V z := by
    dsimp only [V]
    unfold frozenPhaseVariance
    apply integral_nonneg
    intro ω
    apply sum_nonneg
    intro b _
    exact mul_nonneg (mass_nonnegative _ (fun _ => ⟨rp,smallEdge⟩) b) (sq_nonneg _)
  have inte : Integrable V P := (integrable_const ε).mono'
    (measurable_of_countable _).aestronglyMeasurable (cost.mono (fun z hz => by simpa only [Real.norm_eq_abs,abs_of_nonneg (non z)] using hz))
  exact ⟨inte,(integral_mono_ae inte (integrable_const _) cost).trans_eq (by simp)⟩
end GTAll.Service
