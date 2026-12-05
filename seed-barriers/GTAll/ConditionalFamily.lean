import GTAll.ConditionalLabels
import Mathlib.Probability.Distributions.Uniform

namespace GTAll.Clocks
open MeasureTheory Finset
open scoped Classical ENNReal Function
set_option autoImplicit false

variable {S G Ω : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
  [Fintype G] [Nonempty G] [MeasurableSpace G] [DiscreteMeasurableSpace G] [MeasurableSpace Ω]

omit [Fintype G] [Nonempty G] [MeasurableSpace G] [DiscreteMeasurableSpace G] in
private theorem assignment_rectangles (A : G → S → Set Ω) (meas : ∀ g s,MeasurableSet (A g s))
    (D : Set (S × G)) (g : G) :
    MeasurableSet {z : S × Ω | (z.1,g)∈D ∧ z.2∈A g z.1} := by
  have eq : {z : S × Ω | (z.1,g)∈D ∧ z.2∈A g z.1} =
      ⋃ s∈{s | (s,g)∈D},({s}:Set S) ×ˢ A g s := by ext x; simp
  rw [eq]; exact MeasurableSet.biUnion (Set.to_countable _) (fun s _ => (measurableSet_singleton s).prod (meas _ _))

/-- Countable initial assignments, each independently followed by a finite
    uniform graph after conditioning. The event can depend on all labels and
    the entire graph, with the physical good event still restricted to clocks. -/
theorem family_transfer (μ : Measure S) [IsProbabilityMeasure μ] (P : Measure Ω) [IsProbabilityMeasure P]
    (A : G → S → Set Ω) (meas : ∀ g s,MeasurableSet (A g s)) (dis : ∀ s,Pairwise (Disjoint on fun g => A g s))
    {p : ℝ} (graph : ∀ g s,P.real (A g s)=p/(Fintype.card G:ℝ)) (D : Set (S × G)) :
    let U := (PMF.uniformOfFintype G).toMeasure
    (μ.prod P).real {z | ∃ g,(z.1,g)∈D ∧ z.2∈A g z.1}=p*(μ.prod U).real D := by
  classical
  let U := (PMF.uniformOfFintype G).toMeasure
  let T := fun g => {s | (s,g)∈D}
  let Z := fun g => {z : S × Ω | z.1∈T g ∧ z.2∈A g z.1}
  let F := fun g => T g ×ˢ ({g}:Set G)
  have parts : {z : S × Ω | ∃ g,(z.1,g)∈D ∧ z.2∈A g z.1}=⋃ g,Z g := by ext z; simp [Z,T]
  have split : D=⋃ g,F g := by ext z; simp [F,T]
  have dj : Pairwise (Disjoint on Z) := by
    intro g h ne
    exact Set.disjoint_left.mpr (fun _ x y => Set.disjoint_left.mp (dis _ ne) x.2 y.2)
  have df : Pairwise (Disjoint on F) := by
    intro g h ne
    exact Set.disjoint_left.mpr (fun z x y => ne ((Set.mem_singleton_iff.mp x.2).symm.trans (Set.mem_singleton_iff.mp y.2)))
  have atom (g : G) : U.real {g}=1/(Fintype.card G:ℝ) := by
    dsimp [U,measureReal_def]
    rw [PMF.toMeasure_uniformOfFintype_apply _ (measurableSet_singleton _),ENNReal.toReal_div]
    simp
  dsimp only; rw [parts,split,measureReal_iUnion_fintype dj (fun g => assignment_rectangles A meas D g),
    measureReal_iUnion_fintype df (fun g => (Set.to_countable _).measurableSet.prod (measurableSet_singleton g)),mul_sum]
  apply sum_congr rfl; intro g _
  have mass := joint_assignment_event μ P (T g) (A g) (meas g) _ (graph g)
  rw [mass,measureReal_prod_prod,atom]; ring

end GTAll.Clocks
