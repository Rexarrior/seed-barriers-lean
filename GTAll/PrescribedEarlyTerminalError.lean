import GTAll.PrescribedMatchedIgnition
import GTAll.CubicClockEndpoints

namespace GTAll.Prescribed
open GTAll.ClockQueue
open Finset MeasureTheory Filter Real GTAll.ClockMargins GTAll.Endpoints GTAll.Clocks GTAll.GraphPorts

/-- Probability of a macroscopic true closure on a simple completion whose
physical exploration has already stopped by h. The rare independent row
estimate gives an exponential bound before dividing by the simplicity mass. -/
theorem early_terminal_error_given_simple (C : ℝ) :
    ∀ᶠ d : ℝ in atTop,∀ (n k : ℕ),[Nonempty (Fin n)] → [Nonempty (Fin (endCount k))] →
    ∀ (j : Fin n → ℕ) (idx : Fin (endCount k) ≃ (Σ i,Fin (j i))),
    (endCount k:ℝ)=n*d → d^2≤n → (∀ i,|(j i:ℝ)-d|≤C*sqrt d) → (∀ i,0<j i) →
    ∀ [MeasurableSpace (Finset (Fin n))] [DiscreteMeasurableSpace (Finset (Fin n))]
      [Fintype (DegreeGraphs (fun e => (idx e).1))] [Nonempty (DegreeGraphs (fun e => (idx e).1))]
      [MeasurableSpace (DegreeGraphs (fun e => (idx e).1))] [DiscreteMeasurableSpace (DegreeGraphs (fun e => (idx e).1))]
      (ν : Fin n → Measure ℕ),[∀ i,IsProbabilityMeasure (ν i)] → ∀ (a : Fin (n+1)) (target : ℕ)
      (h : ℝ),0≤h → hitProb h≤1/d^2 → (∀ i,(ν i).real {0}=0) → (∀ i,(ν i).real {1}≤1/d) →
      0<a.val → (a.val:ℝ)+earlyCoefficient 1 1*((n:ℝ)/d^2)<target →
    let own := fun e => (idx e).1
    let ha : a.val≤Fintype.card (Fin n) := by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ a.isLt
    let P := inputLaw j ν a.val ha
    let B := {z : ClockInput j | stopped idx z≤h ∧ ∃ g : DegreeGraphs own,
      pairMate (allPairs own z.1.2 z.1.1 k (originalTime idx z.2))∈graphMates own g.val ∧
        target≤(graphTerminal g.val z.1.2 z.1.1).card}
    P.real B/P.real (completedSimpleEvent idx)≤exp (96*d^2-n/d^2) := by
  filter_upwards [original_initial_mass C,eventually_ge_atTop (1:ℝ),eventually_ge_atTop (|C|^2)] with d initial d1 big
  intro n k _ _ j idx total large envelope jp _ _ _ _ _ _ ν _ a target h hn small empty first ap room own ha P B
  have dp := zero_lt_one.trans_le d1
  have cap (v) : (j v:ℝ)≤2*d := by
    have bnd := sqrt_le_sqrt big
    rw [sqrt_sq (abs_nonneg C)] at bnd
    have v' := mul_le_mul_of_nonneg_right ((le_abs_self C).trans bnd) (sqrt_nonneg d)
    rw [mul_self_sqrt dp.le] at v'
    linarith only [(abs_le.mp (envelope v)).2,v']
  have tail := cubic_sample_early j ν a.val ha d1 hn (by norm_num : (0:ℝ)≤1) small cap empty first
  let A := {z : ClockInput j | earlyCoefficient 1 1*((n:ℝ)/d^2)≤
    countTrue (fun _ => fun x : ℕ × ℕ => decide (x.2≤x.1)) (actualRows h z)}
  have incl : B ≤ᵐ[P] A := by
    filter_upwards [simple_terminal_tests j idx ν a.val ha ap jp] with z test
    rintro ⟨halt,g,fit,hit⟩
    have T := (test g fit h).1 halt
    have size : (target:ℝ)≤(graphTerminal g.val z.1.2 z.1.1).card := by exact_mod_cast hit
    change earlyCoefficient 1 1*((n:ℝ)/d^2)≤_
    linarith only [room,size,T]
  have rare : P.real B≤exp (-(n/d^2)) := (ENNReal.toReal_mono (measure_ne_top P A) (measure_mono_ae incl)).trans tail
  have denominator := (simple_matching_ignition_probability j idx ν a target).1
  have cost := initial (endCount k) n k (endCount_eq k) total large j idx envelope
  rw [denominator]
  apply (div_le_div₀ (exp_pos _).le rare (exp_pos _) cost).trans_eq
  rw [←exp_sub]; congr 1; ring
end GTAll.Prescribed
