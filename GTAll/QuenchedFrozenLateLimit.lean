import GTAll.QuenchedAdaptiveLateLimit
import GTAll.QuenchedObservedClosureLaw
import GTAll.QuenchedObservedAtomSupport
namespace GTAll.ERCenter
open Set Filter Topology Real MeasureTheory ProbabilityTheory GTAll.Quenched GTAll.Marks GTAll.Service GTAll.SeedCoupling GTAll.Clocks
open scoped Classical
local instance frozenLateOrder (n : ℕ) : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
local instance frozenLateDiscrete (n : ℕ) : DiscreteMeasurableSpace (Equiv.Perm (Fin n)) := ⟨fun _ => trivial⟩
local instance frozenLateSeed (n : ℕ) : MeasurableSpace (Finset (Fin n)) := ⊤
local instance frozenLateSeedDiscrete (n : ℕ) : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩

/-- The actual late-gap term in the frozen terminal-versus-service bound
tends to zero in environment probability. The seed law and the free-edge
law inside the conclusion are exactly those conditional on the observation. -/
theorem original_frozen_late_gap_vanishes {d : ℕ → ℝ} (c q₀ L κ : ℝ) (cp : 0<c) (qp : 0<q₀)
    (kp : 0<κ) (kq : κ<q₀) (large : 1+16*c/q₀<L/2) (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0))
    (ν : ℕ → Measure ℕ) (μ : ℕ → Measure Bool) [∀ n,IsProbabilityMeasure (ν n)] [∀ n,IsProbabilityMeasure (μ n)]
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n ∧ q₀≤(ν n).real {2})
    (edge : ∀ᶠ n in atTop,(μ n).real {true}=d n/n) (k : ∀ n,PrefixObservation n → Fin (n+1)) :
    let env := referenceEnvironmentLaw ν μ
    let r (e : EnvironmentPoint) := e.2.1
    let H (e : EnvironmentPoint) := (graph e.2.2).induce {i | r e i=1}
    let budget (e : EnvironmentPoint) := (k e.1 (prefixObservation e.2)).val
    let σ (e : EnvironmentPoint) := seeds (V:=Fin e.1) (budget e)
      (by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ (k e.1 (prefixObservation e.2)).isLt)
    let D (e : EnvironmentPoint) := randomEdges (Finset.univ.filter (fun i => 2≤r e i))
    let Q (e : EnvironmentPoint) := Measure.pi (fun _ : ↥(D e) => μ e.1)
    let gap (n : ℕ) := Ico ⌊L*n/(d n)^3⌋₊ ⌈κ*n⌉₊
    let err (e : EnvironmentPoint) := ((σ e).prod (Q e)).real {z |
      (closure (graphFromObservation (r e) (H e) z.2) (r e) z.1).card∈gap e.1}
    Tendsto err (environmentFilter env) (𝓝 0) := by
  intro env r H budget σ D Q gap err
  let U n := (PMF.uniformOfFintype (Equiv.Perm (Fin n))).toMeasure
  let P n := (U n).prod (env n)
  let obs n (z : Equiv.Perm (Fin n) × ReferenceInput n) := prefixObservation z.2
  let size n (z : Equiv.Perm (Fin n) × ReferenceInput n) :=
    (closure (graph z.2.2) z.2.1 (imageSet (prefixTemplate (k n (obs n z))) z.1)).card
  let Y (e : EnvironmentPoint) := (condDistrib (size e.1) (obs e.1) (P e.1) (prefixObservation e.2)).real (gap e.1)
  have lim : Tendsto Y (environmentFilter env) (𝓝 0) :=
    actual_adaptive_late_probability_vanishes c q₀ L κ cp qp kp kq large pos lower upper ν μ atoms edge k
  apply lim.congr'
  change Tendsto (fun n => (env n).real {z | ¬Y ⟨n,z⟩=err ⟨n,z⟩}) atTop (𝓝 0)
  apply tendsto_const_nhds.congr'
  filter_upwards [atoms] with n a
  have supp := original_prefix_observation_supported (n:=n) (ν n) (μ n) a.1
  have eq : ∀ᵐ z ∂env n,Y ⟨n,z⟩=err ⟨n,z⟩ := by
    filter_upwards [supp] with z h
    exact observed_prefix_terminal_size_law (ν n) (μ n) (k n) (gap n) z.1 h.1 (H ⟨n,z⟩) h.2
  exact (congrArg ENNReal.toReal (ae_iff.mp eq)).symm
end GTAll.ERCenter
