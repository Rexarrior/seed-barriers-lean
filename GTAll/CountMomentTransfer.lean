import GTAll.InducedGraphEvents
import GTAll.OrdinaryLargestComponent
import GTAll.PhysicalSusceptibilityGap
import GTAll.OrdinaryRootIdentity

namespace GTAll.Quenched
open Finset MeasureTheory GTAll.Marks
open Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The complete probability law of the induced graph on a frozen
    ordinary set, lifted from event probabilities to arbitrary payoffs. -/
theorem induced_payoff_integral (j N : ℕ) (R : V → ℕ) (μ : Measure Bool) [IsProbabilityMeasure μ]
    (f : SimpleGraph (Ordinary R) → ℝ) :
    (∫ b,f ((graph b).induce {v | R v=1}) ∂Measure.pi (fun _ : Address j V => μ))=
      ∫ b,f (graph b) ∂Measure.pi (fun _ : Address N (Ordinary R) => μ) := by
  letI : MeasurableSpace (SimpleGraph (Ordinary R)) := ⊤
  letI : DiscreteMeasurableSpace (SimpleGraph (Ordinary R)) := ⟨fun _ => trivial⟩
  let P := Measure.pi (fun _ : Address j V => μ)
  let Q := Measure.pi (fun _ : Address N (Ordinary R) => μ)
  let L (b : Address j V → Bool) : SimpleGraph (Ordinary R) := (graph b).induce {v | R v=1}
  let G (b : Address N (Ordinary R) → Bool) := graph b
  have law : P.map L=Q.map G := by
    ext E mE
    rw [Measure.map_apply (measurable_of_countable L) mE,Measure.map_apply (measurable_of_countable G) mE]
    have eq := induced_event_law j N R μ (fun H => H∈E)
    have same : P.real (L ⁻¹' E)=Q.real (G ⁻¹' E) := eq
    have rr := congrArg ENNReal.ofReal same
    rw [ofReal_measureReal (measure_ne_top P (L ⁻¹' E)),ofReal_measureReal (measure_ne_top Q (G ⁻¹' E))] at rr
    exact rr
  have measurable : Measurable f := Measurable.of_discrete
  change (∫ b,f (L b) ∂P)=∫ b,f (G b) ∂Q
  rw [←integral_map (measurable_of_countable L).aemeasurable measurable.aestronglyMeasurable,
    ←integral_map (measurable_of_countable G).aemeasurable measurable.aestronglyMeasurable,law]

/-- Two-sided physical root susceptibility and third susceptibility upper
    estimate on each fixed original label set. -/
theorem induced_root_gap (j : ℕ) (R : V → ℕ) (u : Ordinary R)
    (μ : Measure Bool) [IsProbabilityMeasure μ] (subcrit : Fintype.card (Ordinary R)*μ.real {true}<1) :
    let P := Measure.pi (fun _ : Address j V => μ)
    let p := μ.real {true}
    let δ := 1-Fintype.card (Ordinary R)*p
    let T (b : Address j V → Bool) : ℝ := ordinaryRootSize ((graph b).induce {v | R v=1}) u
    0≤1/δ-(∫ b,T b ∂P) ∧ 1/δ-(∫ b,T b ∂P)≤2*p/δ^4 ∧ (∫ b,(T b)^2 ∂P)≤2/δ^3 := by
  let m := Fintype.card (Ordinary R)
  let Q := Measure.pi (fun _ : Address m (Ordinary R) => μ)
  let T (b : Address m (Ordinary R) → Bool) : ℝ := (closure (graph b) (fun _ => 1) {u}).card
  have root (b : Address m (Ordinary R) → Bool) : (ordinaryRootSize (graph b) u:ℝ)=T b := by
    dsimp only [T]
    rw [threshold_one_component]
    apply congrArg Nat.cast
    unfold ordinaryRootSize
    apply congrArg Finset.card
    ext v; simp only [mem_filter,mem_univ,true_and]
  have first := induced_payoff_integral j m R μ (fun H => (ordinaryRootSize H u:ℝ))
  have second := induced_payoff_integral j m R μ (fun H => (ordinaryRootSize H u:ℝ)^2)
  dsimp only at first second ⊢
  simp_rw [root] at first second
  rw [first,second]
  exact physical_susceptibility_gap u (n:=m) le_rfl μ subcrit

end GTAll.Quenched
