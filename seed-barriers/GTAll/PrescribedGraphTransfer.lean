import GTAll.ConditionedGraphEvents
import GTAll.ClockReindex
import GTAll.InitialSimplicity

namespace GTAll.GraphPorts
open Finset MeasureTheory Filter GTAll.Clocks GTAll.ClockQueue GTAll.Enumeration
set_option autoImplicit false

noncomputable def mass {m n : ℕ} (owner : Fin m → Fin n) (k : ℕ) : ℝ :=
  (simpleMates owner).card*((Nat.doubleFactorial (2*k):ℝ)/m.factorial)

/-- Equality of the canonical indexed port counts and the prescribed degrees
    for every labeling of physical ends. -/
theorem indexed_degree {n m : ℕ} (degree : Fin n → ℕ)
    (idx : Fin m ≃ (Σ i,Fin (degree i))) (i : Fin n) :
    Fintype.card (Port (fun e => (idx e).1) i)=degree i := by
  simpa [Port,Fintype.card_subtype,row] using (clock_row_identities idx (fun _ _ => 0) 0 i).1

theorem original_initial_mass (C : ℝ) :
    ∀ᶠ d : ℝ in atTop,∀ (m n k : ℕ),m=2*k → (m:ℝ)=n*d → d^2≤n →
    ∀ (degree : Fin n → ℕ) (idx : Fin m ≃ (Σ i,Fin (degree i))),
    (∀ i,|(degree i:ℝ)-d|≤C*Real.sqrt d) → Real.exp (-96*d^2)≤mass (fun e => (idx e).1) k := by
  filter_upwards [initial_lower_uniform C] with d reg
  intro m n k eq mean large degree idx env
  subst m
  let D : PairingInstance := ⟨n,k,fun e => (idx e).1⟩
  refine reg D ?_ large ?_
  · change (2:ℝ)*k=n*d; exact_mod_cast mean
  · intro i; change |(Fintype.card (Port (fun e => (idx e).1) i):ℝ)-d|≤_
    rw [indexed_degree]; exact env i

/-- The same graph equality in arbitrary coordinates on the even set of ends;
    the input may be the original array of independent clock rows. -/
theorem indexed_graph_transfer {m n k : ℕ} [Nonempty (Fin m)] (even : m=2*k)
    (degree : Fin n → ℕ) (idx : Fin m ≃ (Σ i,Fin (degree i)))
    [Fintype (DegreeGraphs (fun e => (idx e).1))] [Nonempty (DegreeGraphs (fun e => (idx e).1))]
    [MeasurableSpace (DegreeGraphs (fun e => (idx e).1))] [DiscreteMeasurableSpace (DegreeGraphs (fun e => (idx e).1))]
    {S : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
    (μ : Measure S) [IsProbabilityMeasure μ] (R : S → Fin n → ℕ) (seed : S → Finset (Fin n))
    (bad : Set (S × DegreeGraphs (fun e => (idx e).1))) :
    let owner := fun e => (idx e).1
    let G := (PMF.uniformOfFintype (DegreeGraphs owner)).toMeasure
    let C := Measure.pi (fun i => Measure.pi (fun _ : Fin (degree i) => lifetime))
    (μ.prod C).real {w | ∃ g,(w.1,g)∈bad ∧
      pairMate (allPairs owner (R w.1) (seed w.1) k (originalTime idx w.2))∈graphMates owner g.val}=
      mass owner k*(μ.prod G).real bad := by
  classical
  subst m
  let owner := fun e => (idx e).1
  let D : PairingInstance := ⟨n,k,owner⟩
  let E := {v : S × (Fin (2*k) → ℝ) | ∃ g,(v.1,g)∈bad ∧
    pairMate (allPairs owner (R v.1) (seed v.1) k v.2)∈graphMates owner g.val}
  have law := (MeasurePreserving.id μ).prod (original_law degree idx)
  have meas (g : DegreeGraphs owner) (s : S) :
      MeasurableSet {w : Fin (2*k) → ℝ | pairMate (allPairs owner (R s) (seed s) k w)∈graphMates owner g.val} := by
    let φ := fun (p : Equiv.Perm (Fin (2*k))) => pairMate (GTAll.Pairing.schedule (reserveEnd owner (R s) (seed s))
      (addMark owner (R s) (seed s)) k ∅ (priorityList p))
    have eq : {w : Fin (2*k) → ℝ | pairMate (allPairs owner (R s) (seed s) k w)∈graphMates owner g.val}=
        ⋃ p∈{p | φ p∈graphMates owner g.val},rankCell p := by ext w; simp [rankCell,φ,allPairs]
    rw [eq]; exact MeasurableSet.biUnion (Set.to_countable _) (fun p _ => rank_cell_measurable p)
  have event : MeasurableSet E := by
    have eq : E=⋃ s : S,⋃ g∈{g | (s,g)∈bad},({s}:Set S) ×ˢ
        {w : Fin (2*k) → ℝ | pairMate (allPairs owner (R s) (seed s) k w)∈graphMates owner g.val} := by ext v; simp [E]
    rw [eq]; exact MeasurableSet.iUnion (fun s => MeasurableSet.biUnion (Set.to_countable _) (fun g _ => (measurableSet_singleton s).prod (meas g s)))
  exact (congrArg ENNReal.toReal (law.measure_preimage event.nullMeasurableSet)).trans
    (physical_graph_events D μ R seed bad)
end GTAll.GraphPorts
