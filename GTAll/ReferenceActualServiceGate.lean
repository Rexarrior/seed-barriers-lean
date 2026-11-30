import GTAll.ReferencePhysicalGoodEvent
import GTAll.QueuePrintedEnvironment

namespace GTAll.Service
open MeasureTheory Finset Real Filter Topology GTAll.Quenched GTAll.Marks
open Classical

/-- The coefficient and largest-component gate used by the physical
service implementation holds on the actual threshold-and-edge sample
with probability tending to one, including empty ordinary graphs. -/
theorem actual_service_gate_eventually {d : ℕ → ℝ} {c qmin A : ℝ} (cp : 0<c) (qp : 0<qmin) (Ap : 0<A)
    (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0))
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (μ : ℕ → Measure Bool) [∀ n,IsProbabilityMeasure (μ n)]
    (label : ∀ᶠ n in atTop,(ν n).real {1}=(1-c/d n)/d n) (edge : ∀ᶠ n in atTop,(μ n).real {true}=d n/n)
    (two : ∀ᶠ n in atTop,qmin≤(ν n).real {2}) :
    ∀ᶠ e : EnvironmentPoint in environmentFilter (referenceEnvironmentLaw ν μ),
      (graph e.2.2).induce {v | e.2.1 v=1}∈earlyEnvironmentGate e.2.1 c (d e.1) ((ν e.1).real {2}) (4*(A+1)/(c/2)^2) := by
  filter_upwards [original_reference_good_event cp qp Ap pos lower upper ν μ label edge two,
    actual_coefficients_in_band cp qp pos lower upper ν μ label edge two] with e good coeff
  let H := (graph e.2.2).induce {v | e.2.1 v=1}
  have card : (Fintype.card (Ordinary e.2.1):ℝ)=empiricalAtom 1 e :=
    congrArg (fun k : ℕ => (k:ℝ)) (Fintype.card_subtype (fun i => e.2.1 i=1))
  obtain ⟨count,second,S₂,S₃⟩ := coeff.1
  refine ⟨by rw [card]; exact count,S₂,S₃,second,?_⟩
  intro comp
  obtain ⟨v,eq⟩ : ∃ v,H.connectedComponentMk v=comp := Quot.exists_rep comp
  rw [←eq]
  have same : (ordinaryBlock e.2.1 H (H.connectedComponentMk v)).card=ordinaryRootSize H v := by
    unfold ordinaryBlock ordinaryRootSize
    rw [card_map]
    apply congrArg Finset.card
    ext u
    simp only [mem_filter,mem_univ,true_and,SimpleGraph.ConnectedComponent.eq]
    exact SimpleGraph.reachable_comm
  rw [same]
  exact good.2 v
end GTAll.Service
