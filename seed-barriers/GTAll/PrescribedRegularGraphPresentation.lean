import GTAll.PrescribedGaussianDegreeList
namespace GTAll.Prescribed
open Finset Set MeasureTheory GTAll.GraphPorts GTAll.ClockMargins GTAll.Clocks

/-- The canonical regular list and the Cartesian port model have exactly
the same labelled simple graphs; the underlying graph is fixed pointwise. -/
def regularGraphPresentation {n d : ℕ} (ok : listGraphical (fun _ : Fin n => d)) :
    DegreeGraphs (fun e => (listPortIndex (fun _ : Fin n => d) ok e).1) ≃
    DegreeGraphs (Prod.fst : Fin n × Fin d → Fin n) := by
  have count (i : Fin n) : Fintype.card (Port (Prod.fst : Fin n × Fin d → Fin n) i)=d := by
    let e : Port (Prod.fst : Fin n × Fin d → Fin n) i ≃ Fin d :=
      ⟨fun x => x.val.2,fun j => ⟨(i,j),rfl⟩,fun x => Subtype.ext (Prod.ext x.property.symm rfl),fun _ => rfl⟩
    exact (Fintype.card_congr e).trans (Fintype.card_fin d)
  have same := (list_port_graphs_exact (fun _ : Fin n => d) ok).1
  exact ⟨fun G => ⟨G.val,fun i => ((same G.val).mp G.property i).trans (count i).symm⟩,
    fun G => ⟨G.val,(same G.val).mpr (fun i => (G.property i).trans (count i))⟩,fun _ => rfl,fun _ => rfl⟩

theorem uniform_discrete_graph_equiv {V W : Type*} [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    [MeasurableSpace V] [MeasurableSpace W] [DiscreteMeasurableSpace V] [DiscreteMeasurableSpace W] (e : V ≃ W) :
    MeasurePreserving e (PMF.uniformOfFintype V).toMeasure (PMF.uniformOfFintype W).toMeasure := by
  have em : Measurable e := measurable_of_countable _
  refine ⟨em,Measure.ext_of_singleton (fun j => ?_)⟩
  rw [Measure.map_apply em (measurableSet_singleton _)]
  have one : e ⁻¹' {j}={e.symm j} := by ext i; exact e.apply_eq_iff_eq_symm_apply
  rw [one,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),PMF.uniformOfFintype_apply,
    PMF.uniformOfFintype_apply,Fintype.card_congr e]

attribute [local instance] listWindowSeedSpace listWindowSeedDiscrete

/-- Probability of every integer terminal count test for a regular list is
exactly its probability on the original uniform Cartesian-port graph fibre. -/
theorem list_regular_ignition_on_cartesian_graph {n d : ℕ} (ok : listGraphical (fun _ : Fin n => d))
    (ν : Measure ℕ) [IsProbabilityMeasure ν] (a : Fin (n+1)) (t : ℕ)
    [Fintype (DegreeGraphs (Prod.fst : Fin n × Fin d → Fin n))]
    [Nonempty (DegreeGraphs (Prod.fst : Fin n × Fin d → Fin n))]
    [MeasurableSpace (DegreeGraphs (Prod.fst : Fin n × Fin d → Fin n))]
    [DiscreteMeasurableSpace (DegreeGraphs (Prod.fst : Fin n × Fin d → Fin n))] :
    let σ := seeds (V:=Fin n) a.val (by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ a.isLt)
    let R := Measure.pi (fun _ : Fin n => ν)
    let Q := (PMF.uniformOfFintype (DegreeGraphs (Prod.fst : Fin n × Fin d → Fin n))).toMeasure
    listIgnitionProbability (fun _ : Fin n => d) ok ν t a =
      ((σ.prod R).prod Q).real {w | t≤(graphTerminal w.2.val w.1.2 w.1.1).card} := by
  classical
  intro σ R Q
  let G := DegreeGraphs (fun e => (listPortIndex (fun _ : Fin n => d) ok e).1)
  letI : Fintype G := Fintype.ofFinite _
  letI : Nonempty G := (list_port_graphs_exact (fun _ : Fin n => d) ok).2
  letI : MeasurableSpace G := ⊤
  letI : DiscreteMeasurableSpace G := ⟨fun _ => trivial⟩
  let e := regularGraphPresentation ok
  have law := (MeasurePreserving.id (σ.prod R)).prod (uniform_discrete_graph_equiv e)
  let event := {w : (Finset (Fin n) × (Fin n → ℕ)) × DegreeGraphs (Prod.fst : Fin n × Fin d → Fin n) |
    t≤(graphTerminal w.2.val w.1.2 w.1.1).card}
  exact congrArg ENNReal.toReal (law.measure_preimage event.to_countable.measurableSet.nullMeasurableSet)
end GTAll.Prescribed
