import GTAll.ReferenceObservedPrefixCoordinates
import GTAll.ReferencePhysicalMaskProbability
namespace GTAll.Service
open MeasureTheory Finset Filter Topology Real GTAll.Quenched GTAll.Marks GTAll.Clocks GTAll.Path
open Classical
local instance selectedPrefixMaskSeedSpace {n : ℕ} : MeasurableSpace (Finset (Fin n)) := ⊤
local instance selectedPrefixMaskSeedDiscrete {n : ℕ} : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩
local instance (priority := 2000) selectedPrefixMaskFinEq {n : ℕ} : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq
attribute [local irreducible] manuscriptDeadlineMask selectedCenter projectedCoefficients
set_option maxHeartbeats 1100000

/-- The actual passing mask loses vanishing mass for the specific random
budget used to test each conditional CDF cut. Threshold support and
tightness are deduced from the paper's input hypotheses. -/
theorem mask_for_rounded_observed_prefix {d : ℕ → ℝ} {c qmin B A a₀ C C_m : ℝ}
    (y : ℝ) (cp : 0<c) (qp : 0<qmin) (Bp : 0<B) (Ap : 0<A) (ap : 0<a₀) (Cp : 0<C) (mp : 0<C_m)
    (largeB : 4<(B*qmin/2)*(1/(2*c))^2)
    (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0))
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (μ : ℕ → Measure Bool) [∀ n,IsProbabilityMeasure (μ n)]
    (labels : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n) (edge : ∀ᶠ n in atTop,(μ n).real {true}=d n/n)
    (two : ∀ᶠ n in atTop,qmin≤(ν n).real {2})
    (ord scan : ∀ n,Equiv.Perm (Fin n))
    (walk : ∀ n,∀ r : Fin n → ℕ,∀ H : SimpleGraph (Ordinary r),H.ConnectedComponent → Fin n → Equiv.Perm (Fin n)) :
    let P := referenceEnvironmentLaw ν μ
    let H (e : EnvironmentPoint) := (graph e.2.2).induce {v | e.2.1 v=1}
    let q n := (ν n).real {2}
    let kH (e : EnvironmentPoint) := (selectedCenter (projectedCoefficients c (d e.1) (q e.1) e) e.1 (d e.1) B).1
    let k (e : EnvironmentPoint) := min ⌊kH e+y*sqrt (e.1/(q e.1*(d e.1)^3))⌋₊ e.1
    let σ (e : EnvironmentPoint) := seeds (V:=Fin e.1) (k e) (by simpa only [Fintype.card_fin] using (min_le_right _ e.1))
    let mask (e : EnvironmentPoint) (S : Finset (Fin e.1)) :=
      manuscriptDeadlineMask (graphModel e.2.1 (H e) S (fun _ => 0) (labelOrder (scan e.1))
        (graphWalk e.2.1 (H e) (walk e.1 e.2.1 (H e))) e.1 (e.1+1) none)
        (graphInitial e.2.1 (H e) S (labelOrder (ord e.1))) c (d e.1) (q e.1) B (4*(A+1)/(c/2)^2) a₀ C C_m (kH e)
    Tendsto (fun n => ∫ z,(σ ⟨n,z⟩).real {S | ¬mask ⟨n,z⟩ S} ∂P n) atTop (𝓝 0) := by
  intro P H q kH k σ mask
  have support : ∀ᶠ n in atTop,∀ᵐ v ∂ν n,0<v := by
    filter_upwards [labels] with n h
    rw [ae_iff]
    have eq : {a : ℕ | ¬0<a}=({0}:Set ℕ) := by ext a; simp
    rw [eq]
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp h.1
  have coord := (observed_shifted_prefix_coordinates y cp qp Bp largeB pos lower upper ν μ
    (labels.mono fun _ h => h.2) edge two).2
  apply actual_mask_for_tight_original_budget cp qp Bp Ap ap Cp mp largeB pos lower upper ν μ
    (labels.mono fun _ h => h.2) edge two support (fun n z => k ⟨n,z⟩) (fun n _ => min_le_right _ n) ord scan walk
  intro ε ep
  refine ⟨|y|+1,by positivity,?_⟩
  have small := ((environment_limit_iff P _ y).mp coord 1 zero_lt_one).eventually (gt_mem_nhds ep)
  filter_upwards [small] with n h
  apply lt_of_le_of_lt (measureReal_mono ?_) h
  intro z bad
  change |y|+1 < |((k ⟨n,z⟩:ℝ)-kH ⟨n,z⟩)/sqrt (n/(q n*(d n)^3))| at bad
  let u := ((k ⟨n,z⟩:ℝ)-kH ⟨n,z⟩)/sqrt (n/(q n*(d n)^3))
  change 1≤|u-y|
  have wall : |u|≤|u-y|+|y| := by simpa only [sub_add_cancel] using abs_add_le (u-y) y
  exact (by linarith only [wall,bad] : 1≤|u-y|)
end GTAll.Service
