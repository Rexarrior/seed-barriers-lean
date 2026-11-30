import GTAll.ReferencePhysicalMaskProbability
import GTAll.ReferenceMaskEnvironmentAveraging
import GTAll.ReferenceActualServiceGate
import GTAll.ReferenceRefinedEnvironment
import GTAll.ReferenceSeedCenterTolerance
import GTAll.ReferenceTrueBudget

namespace GTAll.Service
open MeasureTheory Finset Filter Topology Real GTAll.Quenched GTAll.Marks GTAll.Clocks GTAll.Path
open Classical
local instance coordSeedSpace {n : ℕ} : MeasurableSpace (Finset (Fin n)) := ⊤
local instance coordSeedDiscrete {n : ℕ} : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩
local instance (priority := 2000) coordFinEq {n : ℕ} : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq
attribute [local irreducible] manuscriptDeadlineMask selectedCenter projectedCoefficients
set_option maxHeartbeats 1100000

/-- A signed limit at a finite coordinate bounds the original private-mask
loss. The explicit interval of radius |x|+1 suffices for every error level. -/
theorem actual_mask_at_convergent_original_coordinate {d : ℕ → ℝ} {c qmin B A a₀ C C_m : ℝ}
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
    ∀ x : ℝ,Tendsto (fun e : EnvironmentPoint => ((k e.1 e.2:ℝ)-kH e)/sqrt (e.1/(q e.1*(d e.1)^3))) (environmentFilter P) (𝓝 x) →
    Tendsto (fun n => ∫ z,(σ ⟨n,z⟩).real {S | ¬mask ⟨n,z⟩ S} ∂P n) atTop (𝓝 0) := by
  intro P H q kH σ mask x lim
  apply actual_mask_for_tight_original_budget cp qp Bp Ap ap Cp mp largeB pos lower upper ν μ label edge two support k kn ord scan walk
  intro ε ep
  refine ⟨|x|+1,by positivity,?_⟩
  have close := (environment_limit_iff P _ x).mp lim 1 (by norm_num)
  filter_upwards [close.eventually (gt_mem_nhds ep)] with n row
  apply lt_of_le_of_lt (measureReal_mono (μ:=P n) ?_) row
  intro z hz
  change |x|+1 < |((k n z:ℝ)-kH ⟨n,z⟩)/sqrt (n/(q n*(d n)^3))| at hz
  let a := ((k n z:ℝ)-kH ⟨n,z⟩)/sqrt (n/(q n*(d n)^3))
  change 1 ≤ |a-x|
  have tri : |a| ≤ |a-x|+|x| := by simpa only [sub_add_cancel] using abs_add_le (a-x) x
  change |x|+1 < |a| at hz
  linarith only [hz,tri]
end GTAll.Service
