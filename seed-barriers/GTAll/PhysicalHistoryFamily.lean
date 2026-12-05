import GTAll.RawHistoryEvents
import GTAll.OriginalDegreeList

namespace GTAll.Enumeration
open GTAll.Clocks GTAll.ClockQueue GTAll.Pairing GTAll.GraphPorts Finset MeasureTheory
open scoped Classical
set_option autoImplicit false

/-- A realizing graph supplies the simple perfect completion used in the
    conditional history theorem, for the very same labelled ports. -/
theorem graphical_completions {E V : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (owner : E → V) (graph : Nonempty (DegreeGraphs owner)) :
    (univ.filter (fun f : Perfect E => SimpleEnds owner f.val)).Nonempty := by
  classical
  obtain ⟨⟨G,deg⟩⟩ := graph
  let a : Assignments owner G := fun v => Fintype.equivOfCardEq (by rw [←Nat.card_eq_fintype_card (α:=G.neighborSet v),deg v])
  let f := matching owner G a
  exact ⟨⟨f.val,f.property.1⟩,mem_filter.mpr ⟨mem_univ _,f.property.2.1⟩⟩

/-- Original joint law on all initial assignments and raw physical clocks.
    Censoring at extinction is a deterministic test of the visible oriented
    prefix and its thresholds, seeds and interarrival innovations. -/
theorem physical_history_family {k : ℕ} [Nonempty (Fin (endCount k))] {V L : Type*}
    [Fintype V] [DecidableEq V] [MeasurableSpace L] [Countable L] [MeasurableSingletonClass L]
    (owner : Fin (endCount k) → V) (R : L → V → ℕ) (seed : L → Finset V) (μ : Measure L) [IsProbabilityMeasure μ]
    (D m n : ℕ) {d h : ℝ} (d1 : 1≤d) (np : 0<n) (mass : (endCount k:ℝ)=n*d)
    (degree : ∀ v,(ownerRow owner v).card≤D) (cap : (D:ℝ)≤2*d) (graph : Nonempty (DegreeGraphs owner))
    (small : 4*m≤endCount k) (mp : 0<m) (capTime : 4*(endCount k:ℝ)*h≤(m:ℝ)) :
    ∃ I : L → (Fin (endCount k) → ℝ) → (Fin k → ℝ),
      (∀ l,MeasurePreserving (I l) (clockProduct (endCount k)) (clockProduct k)) ∧
      ∀ (event : L → (Fin k → ℝ) → List (Fin (endCount k) × Fin (endCount k)) → Prop)
        (_sections : ∀ l q,MeasurableSet {z | event l z q}),
        let P := μ.prod (clockProduct (endCount k))
        let pairs := fun l w => allPairs owner (R l) (seed l) k w
        let A := {z | event z.1 (I z.1 z.2) ((pairs z.1 z.2).takeWhile (fun e => decide (z.2 e.2≤h)))}
        let S := {z | SimpleEnds owner (pairMate (pairs z.1 z.2))}
        |P.real (A ∩ S)/P.real S-P.real A|≤24*(m:ℝ)*d/n+Real.exp (-(2*(Real.exp (-(1/2:ℝ))-1/2)^2)*m) := by
  classical
  let E := Fin (endCount k)
  letI : MeasurableSpace (Perfect E) := ⊤
  haveI : DiscreteMeasurableSpace (Perfect E) := ⟨fun _ => trivial⟩
  choose I law obs using fun l => physical_history_transfer owner (R l) (seed l) D m n d1 np mass degree cap
    (graphical_completions owner graph) small mp capTime
  refine ⟨I,law,?_⟩
  intro event sections
  let sched := fun l (q : Equiv.Perm E) => schedule (reserveEnd owner (R l) (seed l)) (addMark owner (R l) (seed l)) k ∅ (priorityList q)
  let A := fun l => {w | event l (I l w) ((sched l (Tuple.sort w)).takeWhile (fun e => decide (w e.2≤h)))}
  let S := fun l => {w : E → ℝ | SimpleEnds owner (pairMate (sched l (Tuple.sort w)))}
  have ma (l) : MeasurableSet (A l) := rank_sections _ (fun q =>
    clock_cut_sections (sched l q) h (fun p => (I l) ⁻¹' {z | event l z p}) (fun p => (law l).measurable (sections l p)))
  have ms (l) : MeasurableSet (S l) := rank_sections (fun q => {_w : E → ℝ | SimpleEnds owner (pairMate (sched l q))})
    (fun q => by by_cases x : SimpleEnds owner (pairMate (sched l q)) <;> simp only [x] <;> first | exact MeasurableSet.univ | exact MeasurableSet.empty)
  apply conditional_history_mix μ (clockProduct (endCount k)) _ _ (clock_assignment_sections A ma)
    (clock_assignment_sections S ms) (fun l => matching_mass_common owner (R l) (seed l))
  intro l
  simpa only [←matching_mass_common owner (R l) (seed l)] using obs l (event l) (sections l)
end GTAll.Enumeration
