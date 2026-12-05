import GTAll.OriginalFrozenEnergyBound
import GTAll.OriginalPassingSelectedCenter
namespace GTAll.Service
open Finset MeasureTheory Filter Topology Real GTAll.Quenched GTAll.Clocks GTAll.Revealment GTAll.Marks
open Classical
local instance (priority := 2000) averagedEnergyFinEq {n : ℕ} : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq
set_option maxHeartbeats 750000
attribute [local irreducible] frozenPhaseEnergy dirichlet selectedCenter projectedCoefficients manuscriptDeadlineMask

private theorem finite_dirichlet_nonnegative {I : Type*} [Fintype I] [DecidableEq I]
    (p : ℝ) (hp : 0<p) (h1 : p<1) (f : Bits I → ℂ) :
    0≤dirichlet (fun _ : I => p) f := by
  unfold dirichlet
  exact sum_nonneg (fun i _ => mul_nonneg (mul_nonneg hp.le (sub_nonneg.mpr h1.le))
    (sum_nonneg (fun b _ => mul_nonneg (mass_nonnegative _ (fun _ => ⟨hp,h1⟩) b) (sq_nonneg _))))

/-- Equation (qc-actualenergy), with the actual edge Dirichlet form and
original exponential clocks at each environment. The outer law observes
the threshold labels and their induced ordinary subgraph. The estimate is
pointwise in that environment before averaging, so the outer graph law may
even be varied. The conditional energy is integrable for all large n. -/
theorem averaged_original_phase_energy {d : ℕ → ℝ} {qmin c B J K₀ C_A a₀ C₀ C_m : ℝ}
    (qp : 0<qmin) (cp : 0<c) (Bp : 0<B) (Jp : 3≤J) (Kp : B<K₀) (Dp : 0<C_A)
    (small : a₀≤1/64) (smallc : c*a₀≤1/64) (cm : 1≤C_m)
    (largeB : 4<(B*qmin/2)*(1/(2*c))^2) (chooseJ : 8*c≤qmin*(1/(2*c)/2)*(J-1)*B)
    (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0)) (t : ℝ) :
    ∃ C>0,∃ c₇>0,∃ c₈>0,∃ A≥0,
    (∀ j : ℕ,Tendsto (fun n : ℕ => (n:ℝ)^j*(C*(n+1)*exp (-c₇*n/((d n)^5*(log n)^10))+
      C*exp (-c₈*n/((d n)^4*(log n)^2)))) atTop (𝓝 0)) ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (ν : ℕ → Measure ℕ) [∀ l,IsProbabilityMeasure (ν l)] (μ : ℕ → Measure Bool) [∀ l,IsProbabilityMeasure (μ l)],
    (∀ᵐ v ∂ν n,0<v) → qmin≤(ν n).real {2} →
    ∀ (budget : ∀ r : Fin n → ℕ,SimpleGraph (Ordinary r) → ℕ) (kn : ∀ r H,budget r H≤n)
      (ord scan : Equiv.Perm (Fin n)) (walk : ∀ r : Fin n → ℕ,∀ H : SimpleGraph (Ordinary r),
        H.ConnectedComponent → Fin n → Equiv.Perm (Fin n)),
    let q := (ν n).real {2}
    let P := referenceEnvironmentLaw ν μ n
    let energy (z : ReferenceInput n) := (fun (H : SimpleGraph (Ordinary z.1)) =>
      let θ := selectedCenter (projectedCoefficients c (d n) q ⟨n,z⟩) n (d n) B
      frozenPhaseEnergy (kn z.1 H) z.1 H ord scan (walk z.1 H) (d n) q c B J K₀ C_A a₀ C₀ C_m θ.1 θ.2 t)
        ((graph z.2).induce {v | z.1 v=1})
    let η := C*(n+1)*exp (-c₇*n/((d n)^5*(log n)^10))+C*exp (-c₈*n/((d n)^4*(log n)^2))
    Integrable energy P ∧ (∫ z,energy z ∂P)≤A*(log n)^2+2*(n:ℝ)^2*η := by
  obtain ⟨C,Cp,c₇,p₇,c₈,p₈,A,An,decay,pay⟩ := physical_frozen_energy_bound
    (C₀:=C₀) qp cp Bp Jp Kp Dp small smallc cm largeB chooseJ pos lower upper t
  have centers := actual_passing_selected_center cp qp Bp largeB pos lower upper
  have rate := (deadline_mask_small_terms 0 pos lower upper).2 1 (by decide)
  simp only [pow_zero,pow_one,mul_one] at rate
  refine ⟨C,Cp,c₇,p₇,c₈,p₈,A,An,decay,?_⟩
  filter_upwards [pay,centers,pos,eventually_gt_atTop (0:ℕ),rate.eventually (gt_mem_nhds zero_lt_one)] with n all exactCenter dp nz smallEdge
  intro ν _ μ _ support qminBound budget kn ord scan walk q P energy η
  let R := Measure.pi (fun _ : Fin n => ν n)
  let U := Measure.pi (fun _ : Address n (Fin n) => μ n)
  have labels : ∀ᵐ z ∂P,∀ v,0<z.1 v := by
    have r : ∀ᵐ x ∂R,∀ v,0<x v := ae_all_iff.mpr (fun v => (coordinate_law (fun _ : Fin n => ν n) v).quasiMeasurePreserving.ae support)
    exact (Measure.quasiMeasurePreserving_fst (μ:=R) (ν:=U)).ae r
  have rp : 0<d n/n := div_pos dp (by exact_mod_cast nz)
  have cost : ∀ᵐ z ∂P,energy z≤A*(log n)^2+2*(n:ℝ)^2*η := by
    filter_upwards [labels] with z rv
    let H := (graph z.2).induce {v | z.1 v=1}
    let e : EnvironmentPoint := ⟨n,z⟩
    let θ := selectedCenter (projectedCoefficients c (d n) q e) n (d n) B
    have bound := all q ⟨qminBound,measureReal_le_one⟩ (budget z.1 H) (kn _ _) z.1 rv H ord scan (walk z.1 H) θ.1 θ.2
    apply bound
    rintro ⟨S,pass⟩
    exact exactCenter q ⟨qminBound,measureReal_le_one⟩ C_A a₀ C₀ C_m _ z z.1 H rfl rfl (fun _ => rfl) rv S ord scan (walk z.1 H) pass
  have non (z) : 0≤energy z := by
    dsimp only [energy]
    unfold frozenPhaseEnergy
    apply integral_nonneg
    intro ω
    exact finite_dirichlet_nonnegative _ rp smallEdge _
  have integrable : Integrable energy P := (integrable_const (A*(log n)^2+2*(n:ℝ)^2*η)).mono'
    (measurable_of_countable _).aestronglyMeasurable (cost.mono (fun z h => by simpa only [Real.norm_eq_abs,abs_of_nonneg (non z)] using h))
  exact ⟨integrable,(integral_mono_ae integrable (integrable_const _) cost).trans_eq (by simp)⟩
end GTAll.Service
