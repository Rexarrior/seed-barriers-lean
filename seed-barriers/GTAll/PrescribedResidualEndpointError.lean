import GTAll.PrescribedMatchedIgnition
import GTAll.PrescribedWindowEndpointMeans
namespace GTAll.Prescribed
open GTAll.ClockQueue
open Finset MeasureTheory Filter Real GTAll.ClockMargins GTAll.Endpoints GTAll.Clocks GTAll.GraphPorts

/-- At the exposed endpoint, failure of any target at most the ceiling
of n(1−η−ε) incurs the original simple-graph concentration price.
The ceiling is exact because the true terminal count is an integer. -/
theorem residual_endpoint_ignition_error_given_simple (C β : ℝ) (non : 0≤β) (below : β<1) :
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
    let η := (∑ i,((marksLaw (j i) U).prod ν).real {v | v.1<v.2})/n
    target≤⌈(n:ℝ)-n*η-n*ε⌉₊ →
    let B := {z : ClockInput j | U<stopped idx z ∧ ∃ g : DegreeGraphs own,
      pairMate (allPairs own z.1.2 z.1.1 k (originalTime idx z.2))∈graphMates own g.val ∧
        (graphTerminal g.val z.1.2 z.1.1).card<target}
    P.real B/P.real (completedSimpleEvent idx)≤2*exp (96*d^2-2*n*ε^2) := by
  filter_upwards [endpoint_count_at_beta C β non below] with d physical
  intro n k _ _ j idx total large envelope jp _ _ _ _ _ _ ν _ a target ε ap ep own ha P U η room B
  letI (v : Fin n) : IsProbabilityMeasure ((fun _ : Fin n => ν) v) := inferInstanceAs (IsProbabilityMeasure ν)
  have prob := physical n k j idx total large envelope jp ν a.val ha ap ε ep
  let fits (z : ClockInput j) (g : DegreeGraphs own) :=
    pairMate (allPairs own z.1.2 z.1.1 k (originalTime idx z.2))∈graphMates own g.val
  have same : completedSimpleEvent idx={z | ∃ g,fits z g} := Set.ext fun z => completed_simple_iff_fits idx z
  rw [same]
  apply (div_le_div_of_nonneg_right (measureReal_mono (μ:=P) ?_) measureReal_nonneg).trans prob.2.2
  rintro z ⟨live,g,fit,small⟩
  have loss := (Nat.lt_ceil.mp (small.trans_le room))
  refine ⟨live,g,fit,Or.inl ?_⟩
  change (n:ℝ)*η+n*ε<(n:ℝ)-(graphTerminal g.val z.1.2 z.1.1).card
  linarith only [loss]
end GTAll.Prescribed
