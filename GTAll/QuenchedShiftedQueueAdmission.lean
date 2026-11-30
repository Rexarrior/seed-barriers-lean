import GTAll.ReferenceObservedPrefixCoordinates
import GTAll.QuenchedObservedAtomSupport
import GTAll.ReferenceTrueBudget
namespace GTAll.ERCenter
open Finset Set Filter Topology Real MeasureTheory GTAll.Quenched GTAll.Marks
open scoped Classical
local instance queueCutPerm (n : ℕ) : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
local instance queueCutPermDiscrete (n : ℕ) : DiscreteMeasurableSpace (Equiv.Perm (Fin n)) := ⟨fun _ => trivial⟩

/-- At the actual rounded observed prefix, every entrance condition for
the integrated early-queue estimate holds with environment probability
tending to one. The comparison budget is selected after seeing the labels
and the entire ordinary graph. -/
theorem actual_selected_prefix_queue_admission {d : ℕ → ℝ} {c qmin B : ℝ} (y : ℝ)
    (cp : 0<c) (qp : 0<qmin) (Bp : 0<B) (largeB : 4<(B*qmin/2)*(1/(2*c))^2)
    (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0))
    (ν : ℕ → Measure ℕ) (μ : ℕ → Measure Bool) [∀ n,IsProbabilityMeasure (ν n)] [∀ n,IsProbabilityMeasure (μ n)]
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n ∧ qmin≤(ν n).real {2})
    (edge : ∀ᶠ n in atTop,(μ n).real {true}=d n/n) :
    let P := referenceEnvironmentLaw ν μ
    let q n := (ν n).real {2}
    let H (i : EnvironmentPoint) := (graph i.2.2).induce {v | i.2.1 v=1}
    let w (n : ℕ) := sqrt (n/(q n*(d n)^3))
    let k (i : EnvironmentPoint) := prefixObservedCenter c (d i.1) (q i.1) B (prefixObservation i.2)
    let a (i : EnvironmentPoint) := min ⌊k i+y*w i.1⌋₊ i.1
    ∀ᶠ i : EnvironmentPoint in environmentFilter P,(∀ v,0 < i.2.1 v) ∧
        |d i.1*(1-(Fintype.card (Ordinary i.2.1):ℝ)*(d i.1/i.1))-c|≤c/8 ∧
        ordinaryPower (H i) 2≤2*i.1/c ∧ ordinaryPower (H i) 3≤2*i.1*(d i.1)^2/c^3 ∧
        (a i:ℝ)≤(c^2/qmin+(|y|+1))*i.1/(d i.1)^4 := by
  intro P q H w k a
  have label := atoms.mono (fun _ h => h.2.1)
  have two := atoms.mono (fun _ h => h.2.2)
  have band := actual_coefficients_in_band cp qp pos lower upper ν μ label edge two
  have shifted := (observed_shifted_prefix_coordinates y cp qp Bp largeB pos lower upper ν μ label edge two).2
  have near := shifted.abs.eventually (gt_mem_nhds (lt_add_one |y|))
  have limit := bounded_reference_budget cp qp Bp largeB pos lower upper ν μ label edge two
    (fun i => (a i:ℝ)) (|y|+1) (by
      simpa only [a,k,w,q,prefix_observed_center_exact] using near.mono fun i h => h.le)
  have positive : ∀ᶠ i : EnvironmentPoint in environmentFilter P,∀ v,0 < i.2.1 v := by
    change Tendsto _ atTop (𝓝 0)
    apply tendsto_const_nhds.congr'
    filter_upwards [atoms] with n row
    have law := (original_prefix_observation_supported (n:=n) (ν n) (μ n) row.1).mono (fun _ h => h.1)
    exact (congrArg ENNReal.toReal (ae_iff.mp law)).symm
  filter_upwards [positive,band,limit] with i p b size
  refine ⟨p,?_,b.1.2.2.1.2,b.1.2.2.2.2,?_⟩
  · simpa only [Ordinary,Fintype.card_subtype,empiricalCoefficients,empiricalAtom] using b.1.1
  · simpa only [abs_of_nonneg (by positivity : 0≤|y|+1)] using size
end GTAll.ERCenter
