import GTAll.ReferenceMaskEnvironmentAveraging
import GTAll.ReferenceActualServiceGate
import GTAll.ReferenceRefinedEnvironment
import GTAll.ReferenceSeedCenterTolerance
import GTAll.ReferenceTrueBudget

namespace GTAll.Service
open MeasureTheory Finset Filter Topology Real GTAll.Quenched GTAll.Marks GTAll.Clocks GTAll.Path
open Classical
local instance maskPhysicalSeedSpace {n : ℕ} : MeasurableSpace (Finset (Fin n)) := ⊤
local instance maskPhysicalSeedDiscrete {n : ℕ} : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩
local instance (priority := 2000) maskPhysicalFinEq {n : ℕ} : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq
attribute [local irreducible] manuscriptDeadlineMask selectedCenter projectedCoefficients
set_option maxHeartbeats 1100000

/-- Under tightness of the budget in units w_q about the physical selected center,
all six printed tests and the good-event gate pass jointly with probability tending
to one under the original graph, threshold and exact private seed laws. -/
theorem actual_mask_for_tight_original_budget {d : ℕ → ℝ} {c qmin B A a₀ C C_m : ℝ}
    (cp : 0<c) (qp : 0<qmin) (Bp : 0<B) (Ap : 0<A) (ap : 0<a₀) (Cp : 0<C) (mp : 0<C_m)
    (largeB : 4<(B*qmin/2)*(1/(2*c))^2)
    (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0))
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (μ : ℕ → Measure Bool) [∀ n,IsProbabilityMeasure (μ n)]
    (label : ∀ᶠ n in atTop,(ν n).real {1}=(1-c/d n)/d n) (edge : ∀ᶠ n in atTop,(μ n).real {true}=d n/n)
    (two : ∀ᶠ n in atTop,qmin≤(ν n).real {2}) (support : ∀ᶠ n in atTop,∀ᵐ v ∂ν n,0<v)
    (k : ∀ n,ReferenceInput n → ℕ) (kn : ∀ n z,k n z≤n) (ord scan : ∀ n,Equiv.Perm (Fin n))
    (walk : ∀ n,∀ r : Fin n → ℕ,∀ H : SimpleGraph (Ordinary r),H.ConnectedComponent → Fin n → Equiv.Perm (Fin n)) :
    let P := referenceEnvironmentLaw ν μ
    let H (e : EnvironmentPoint) := (graph e.2.2).induce {v | e.2.1 v=1}
    let q n := (ν n).real {2}
    let kH (e : EnvironmentPoint) := (selectedCenter (projectedCoefficients c (d e.1) (q e.1) e) e.1 (d e.1) B).1
    let σ (e : EnvironmentPoint) := seeds (V:=Fin e.1) (k e.1 e.2) (by simpa only [Fintype.card_fin] using kn e.1 e.2)
    let mask (e : EnvironmentPoint) (S : Finset (Fin e.1)) :=
      manuscriptDeadlineMask (graphModel e.2.1 (H e) S (fun _ => 0) (labelOrder (scan e.1))
        (graphWalk e.2.1 (H e) (walk e.1 e.2.1 (H e))) e.1 (e.1+1) none)
        (graphInitial e.2.1 (H e) S (labelOrder (ord e.1))) c (d e.1) (q e.1) B (4*(A+1)/(c/2)^2) a₀ C C_m (kH e)
    (∀ ε>0,∃ X>0,∀ᶠ n : ℕ in atTop,
      (P n).real {z | X < |((k n z:ℝ)-kH ⟨n,z⟩)/sqrt (n/(q n*(d n)^3))|} < ε) →
    Tendsto (fun n => ∫ z,(σ ⟨n,z⟩).real {S | ¬mask ⟨n,z⟩ S} ∂P n) atTop (𝓝 0) := by
  intro P H q kH σ mask tight
  have gate := actual_service_gate_eventually cp qp Ap pos lower upper ν μ label edge two
  have bands := original_three_refined_bands cp qp pos lower upper ν μ label edge two a₀ C ap Cp
  have near := original_center_mask_of_tight_coordinates P Bp qp mp pos two lower upper
    (fun e => (k e.1 e.2:ℝ)) kH tight
  have kcap := bounded_reference_budget cp qp Bp largeB pos lower upper ν μ label edge two kH 0
    (.of_forall (fun e => by simp only [kH,q,sub_self,zero_div,abs_zero,le_refl]))
  simp only [abs_zero,add_zero] at kcap
  have labels : ∀ᶠ e : EnvironmentPoint in environmentFilter P,∀ v,0<e.2.1 v := by
    change Tendsto (fun n => (P n).real {z | ¬∀ v,0<z.1 v}) atTop (𝓝 0)
    apply tendsto_const_nhds.congr'
    filter_upwards [support] with n supp
    have r : ∀ᵐ x ∂Measure.pi (fun _ : Fin n => ν n),∀ v,0<x v :=
      ae_all_iff.mpr (fun v => (Measure.tendsto_eval_ae_ae (μ:=fun _ : Fin n => ν n) (i:=v)).eventually supp)
    have h : ∀ᵐ z ∂P n,∀ v,0<z.1 v := (Measure.quasiMeasurePreserving_fst
      (μ:=Measure.pi (fun _ : Fin n => ν n)) (ν:=Measure.pi (fun _ : Address n (Fin n) => μ n))).ae r
    exact (congrArg ENNReal.toReal (ae_iff.mp h)).symm
  let C₀ := c^2/qmin+B/C_m
  have cn : 0≤C₀ := add_nonneg (div_nonneg (sq_nonneg c) qp.le) (div_nonneg Bp.le mp.le)
  apply mask_failure_from_environment_tests (C₀:=C₀) cp Bp cn mp pos lower upper ν μ edge k kn kH ord scan walk
  have idx := environment_index_tendsto P
  have lg := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  filter_upwards [gate,bands,near,kcap,labels,idx.eventually label,idx.eventually pos,
    idx.eventually (lg.eventually_ge_atTop 1)] with e env refined close center positive atom dp largeLog
  have budget : (k e.1 e.2:ℝ)≤C₀*e.1/(d e.1)^4 := by
    let u := B*e.1/(d e.1)^4
    have non : 0≤u := div_nonneg (mul_nonneg Bp.le (Nat.cast_nonneg _)) (pow_nonneg dp.le _)
    have price : u/(log e.1)^5/C_m≤u/C_m :=
      div_le_div_of_nonneg_right (div_le_self non (one_le_pow₀ largeLog)) mp.le
    have diff := ((le_abs_self _).trans close).trans price
    calc (k e.1 e.2:ℝ) ≤ c^2/qmin*e.1/(d e.1)^4+u/C_m := by linarith only [diff,center]
         _ = _ := by dsimp only [u,C₀]; ring
  obtain ⟨first,sus,second⟩ := refined
  rw [atom] at first
  exact ⟨env,positive,budget,first,sus,second,close⟩
end GTAll.Service
