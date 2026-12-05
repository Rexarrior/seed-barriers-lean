import GTAll.QuenchedSharedClockPhaseJensen
import GTAll.QuenchedNumericalCompletedRows
import GTAll.MeasurableEnergy
import GTAll.DeadlineWordTails
namespace GTAll.Service
open Finset MeasureTheory GTAll.Energy GTAll.Quenched GTAll.Revealment
open Classical
variable {V C : Type*} [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C]
set_option maxHeartbeats 1000000
attribute [local irreducible] physicalWord ordinaryMass expectedMass originalField

/-- Joint numerical measurability and unit norm bounds for both physical
conditional means, including a seed that fails the deadline mask. -/
theorem physical_clock_mean_properties (M : Model V C) (order : List (C×V))
    (cap K h : ℕ) (τ p α t w : ℝ) (pass : Bool) (μ : Measure Bool) [IsProbabilityMeasure μ]
    :
    let N := withCaps M cap K
    let I := randomEdges M.slow
    let U := PhysicalCell V K (Fintype.card V)
    let P := Measure.pi (fun _ : ↥I ⊕ U => μ)
    let s := initial order (∅ : Finset C)
    let b (x : Bits (↥I⊕U)) := liftFree I (fun i => x (.inl i))
    let A (ω : V → ℝ) := through (withDelay N ω) τ
    let X (x : Bits (↥I⊕U)) (ω : V → ℝ) := originalField (A ω) order (b x) τ p α
    let sharp (x : Bits (↥I⊕U)) (ω : V → ℝ) :=
      α*((ordinaryMass (fun i => (members M i).card) s.seen K (wordColumns M
        (physicalWord (A ω) (b x) K (Fintype.card V) s (fun i => x (.inr i)))) h:ℝ)-expectedMass M s.seen p h)
    let Φ x ω := unitPhase t w (if pass then X x ω else 0)
    let Ψ x ω := unitPhase t w (if pass then sharp x ω else 0)
    Measurable (fun ω => ∫ x,Φ x ω ∂P) ∧ Measurable (fun ω => ∫ x,Ψ x ω ∂P) ∧
      (∀ ω,‖∫ x,Φ x ω ∂P‖≤1) ∧ (∀ ω,‖∫ x,Ψ x ω ∂P‖≤1) := by
  intro N I U P s b A X sharp Φ Ψ
  have Φm (x : Bits (↥I⊕U)) : Measurable (Φ x) := by
    by_cases yes : pass=true
    · unfold Φ
      simp only [yes,if_true]
      change Measurable (fun ω : V → ℝ => unitPhase t w (originalField (withDelay (through N τ) ω) order (b x) τ p α))
      exact measurable_phase_field (Ω:=V → ℝ) (through N τ)
        (fun (i : V) (ω : V → ℝ) => ω i) (fun i => measurable_pi_apply i) order (b x) τ p α t w
    · simp only [Φ,if_neg yes,measurable_const]
  have Ψm (x : Bits (↥I⊕U)) : Measurable (Ψ x) := by
    by_cases yes : pass=true
    · let f := fun cols => α*((ordinaryMass (fun i => (members M i).card) s.seen K cols h:ℝ)-expectedMass M s.seen p h)
      have m : Measurable (sharp x) := numerical_completed_column_observation (Ω:=V → ℝ) N (fun (i : V) (ω : V → ℝ) => ω i)
        (fun i => measurable_pi_apply i) order (b x) τ K (fun i => x (.inr i)) f
      simp only [Ψ,yes,if_true]
      exact Complex.continuous_exp.measurable.comp ((Complex.continuous_ofReal.measurable.comp
        ((m.const_mul t).div_const w)).mul_const Complex.I)
    · simp only [Ψ,if_neg yes,measurable_const]
  have joint (G : Bits (↥I⊕U) → (V → ℝ) → ℂ) (gm : ∀ x,Measurable (G x)) :
      Measurable (fun y : Bits (↥I⊕U) × (V → ℝ) => G y.1 y.2) :=
    (measurable_from_prod_countable (f:=fun y : (V → ℝ) × Bits (↥I⊕U) => G y.2 y.1) gm).comp measurable_swap
  have bound (G : Bits (↥I⊕U) → (V → ℝ) → ℂ) (bg : ∀ x ω,‖G x ω‖≤1) (ω) :
      ‖∫ x,G x ω ∂P‖≤1 := (norm_integral_le_integral_norm _).trans
        ((integral_mono Integrable.of_finite (integrable_const (1:ℝ)) (fun x => bg x ω)).trans_eq (by simp [P]))
  refine ⟨((joint Φ Φm).stronglyMeasurable.integral_prod_left').measurable,
    ((joint Ψ Ψm).stronglyMeasurable.integral_prod_left').measurable, bound Φ ?_, bound Ψ ?_⟩
  · intro x ω
    simp [Φ,unitPhase,Complex.norm_exp]
  · intro x ω
    simp [Ψ,unitPhase,Complex.norm_exp]
end GTAll.Service
