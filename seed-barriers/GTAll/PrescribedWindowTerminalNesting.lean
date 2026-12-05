import GTAll.GraphSizeNesting
import GTAll.PrescribedWindowAllBudgets

namespace GTAll.ClockMargins
open MeasureTheory Finset GTAll.GraphPorts GTAll.Clocks GTAll.GaussianLimit Filter Topology

noncomputable def prescribedIgnition {n k : ℕ} (deg : Fin n → ℕ) (ν : Fin n → Measure ℕ)
    [∀ i,IsProbabilityMeasure (ν i)] (idx : Fin (endCount k) ≃ (Σ i,Fin (deg i)))
    [MeasurableSpace (Finset (Fin n))] [DiscreteMeasurableSpace (Finset (Fin n))]
    [Fintype (DegreeGraphs (fun e => (idx e).1))] [Nonempty (DegreeGraphs (fun e => (idx e).1))]
    [MeasurableSpace (DegreeGraphs (fun e => (idx e).1))] [DiscreteMeasurableSpace (DegreeGraphs (fun e => (idx e).1))]
    (target : ℕ) (a : Fin (n+1)) :=
  (graphLaw deg ν idx a.val (by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ a.isLt)).real
    {w | target≤(graphTerminal w.2.val w.1.2 w.1.1).card}

/-- Exact monotonicity in all n+1 seed sizes on the uniform labelled simple
graph of the specified degree list, including the ceiling in the target. -/
theorem prescribed_ignition_monotone {n k : ℕ} (deg : Fin n → ℕ) (ν : Fin n → Measure ℕ)
    [∀ i,IsProbabilityMeasure (ν i)] (idx : Fin (endCount k) ≃ (Σ i,Fin (deg i)))
    [MeasurableSpace (Finset (Fin n))] [DiscreteMeasurableSpace (Finset (Fin n))]
    [Fintype (DegreeGraphs (fun e => (idx e).1))] [Nonempty (DegreeGraphs (fun e => (idx e).1))]
    [MeasurableSpace (DegreeGraphs (fun e => (idx e).1))] [DiscreteMeasurableSpace (DegreeGraphs (fun e => (idx e).1))]
    (target : ℕ) : Monotone (prescribedIgnition deg ν idx target) := by
  intro a b ab
  have aok : a.val≤Fintype.card (Fin n) := by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ a.isLt
  have bok : b.val≤Fintype.card (Fin n) := by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ b.isLt
  have bound := (graph_size_nesting ν idx (show a.val≤b.val from ab) aok bok ((target:ℝ)-1) 0 0).1
  have strict (v : ℕ) : (target:ℝ)-1<(v:ℝ) ↔ target≤v := by
    rw [sub_lt_iff_lt_add]
    exact_mod_cast (Nat.lt_succ_iff : target<v+1 ↔ target≤v)
  simpa only [prescribedIgnition,strict] using bound

end GTAll.ClockMargins
