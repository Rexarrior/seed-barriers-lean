import GTAll.PrescribedMatchedIgnition
import GTAll.PrescribedWindowEndpointMeans
namespace GTAll.Prescribed
open GTAll.ClockQueue
open Finset MeasureTheory Filter Real GTAll.ClockMargins GTAll.Endpoints GTAll.Clocks GTAll.GraphPorts

/-- The probability of failure of a given macroscopic ignition target,
conditional on a simple completion and on the event of survival in the
numerator, is bounded by the printed endpoint error. There is no division
by the probability of survival. -/
theorem endpoint_ignition_error_given_simple (C β : ℝ) (non : 0≤β) (below : β<1) :
    ∀ᶠ d : ℝ in atTop,∀ (n k : ℕ),[Nonempty (Fin n)] → [Nonempty (Fin (endCount k))] →
    ∀ (j : Fin n → ℕ) (idx : Fin (endCount k) ≃ (Σ i,Fin (j i))),
    (endCount k:ℝ)=n*d → d^2≤n → (∀ i,|(j i:ℝ)-d|≤C*sqrt d) → (∀ i,0<j i) →
    ∀ [MeasurableSpace (Finset (Fin n))] [DiscreteMeasurableSpace (Finset (Fin n))]
      [Fintype (DegreeGraphs (fun e => (idx e).1))] [Nonempty (DegreeGraphs (fun e => (idx e).1))]
      [MeasurableSpace (DegreeGraphs (fun e => (idx e).1))] [DiscreteMeasurableSpace (DegreeGraphs (fun e => (idx e).1))]
      (ν : Measure ℕ),[IsProbabilityMeasure ν] → ∀ (a : Fin (n+1)) (target : ℕ) (ε : ℝ),0<a.val → 0<ε →
    let own := fun e => (idx e).1
    let ha : a.val≤Fintype.card (Fin n) := by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ a.isLt
    let P := inputLaw j (fun _ => ν) a.val ha
    let U := clockTime β
    let δ := (∑ i,(marksLaw (j i) U).real {v | v<2})/n
    (target:ℝ)≤n*ν.real {2}*(1-δ)-n*ε →
    let B := {z : ClockInput j | U<stopped idx z ∧ ∃ g : DegreeGraphs own,
      pairMate (allPairs own z.1.2 z.1.1 k (originalTime idx z.2))∈graphMates own g.val ∧
        (graphTerminal g.val z.1.2 z.1.1).card<target}
    P.real B/P.real (completedSimpleEvent idx)≤2*exp (96*d^2-2*n*ε^2) := by
  filter_upwards [endpoint_count_at_beta C β non below] with d physical
  intro n k _ _ j idx total large envelope jp _ _ _ _ _ _ ν _ a target ε ap ep own ha P U δ room B
  letI (v : Fin n) : IsProbabilityMeasure ((fun _ : Fin n => ν) v) := inferInstanceAs (IsProbabilityMeasure ν)
  have prob := physical n k j idx total large envelope jp ν a.val ha ap ε ep
  let fits (z : ClockInput j) (g : DegreeGraphs own) :=
    pairMate (allPairs own z.1.2 z.1.1 k (originalTime idx z.2))∈graphMates own g.val
  have same : completedSimpleEvent idx={z | ∃ g,fits z g} := Set.ext fun z => completed_simple_iff_fits idx z
  rw [same]
  apply (div_le_div_of_nonneg_right (measureReal_mono (μ:=P) ?_) measureReal_nonneg).trans prob.2.2
  rintro z ⟨live,g,fit,small⟩
  exact ⟨live,g,fit,Or.inr ((show ((graphTerminal g.val z.1.2 z.1.1).card:ℝ)<target by exact_mod_cast small).trans_le room)⟩
end GTAll.Prescribed
