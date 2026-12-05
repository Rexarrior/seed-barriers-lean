import GTAll.ReferenceWordProbability
namespace GTAll.Service
open Finset Set MeasureTheory GTAll.Quenched GTAll.Marks GTAll.Path GTAll.Revealment
open Classical
attribute [local instance 2000] wordProbabilityEq

/-- Exact agreement at a rank shared by two physical words. In particular,
the reference in the full queue-sign bound has the short-word law used in
the conditional Gaussian limit. Orders and frozen delays may differ. -/
theorem original_reference_value_law_across_horizons {n : ℕ} (r : Fin n → ℕ) (H : SimpleGraph {v // r v=1})
    [DecidableEq H.ConnectedComponent] (S : Finset (Fin n)) (delay delay' : Fin n → ℝ)
    (ord scan ord' scan' : Equiv.Perm (Fin n))
    (walk walk' : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n)) (f h g : ℕ) (hf : h≤f) (hg : h≤g)
    {p : ℝ} (hp : 0<p) (p1 : p<1) (α : ℝ) (A : Set ℝ) (ma : MeasurableSet A) :
    let M := graphModel r H S delay (labelOrder scan) (graphWalk r H walk) n (n+1) none
    let seen := (initial (graphInitial r H S (labelOrder ord)) (∅ : Finset H.ConnectedComponent)).seen
    let I := PhysicalCell (Fin n) f (Fintype.card (Fin n))
    let P := Measure.pi (fun _ : ↥(randomEdges M.slow) ⊕ I => coin p p1.le)
    let value x := α*((ordinaryMass (fun u => (members M u).card) seen f (wordColumns M (earlyGraphWord r H S delay ord scan walk f x)) h:ℝ)-
      expectedMass M seen p h)
    P.real (value ⁻¹' A)=(wordReferenceLaw r H S delay' ord' scan' walk' g h p p1.le α : Measure ℝ).real A := by
  intro M seen I P value
  have left := word_reference_canonical r H S delay ord scan walk f h hf hp p1 α
  have right := word_reference_canonical r H S delay' ord' scan' walk' g h hg hp p1 α
  rw [←left.trans right.symm]
  have eq : seen=univ.filter (fun u => S∈seedHit (ordinaryBlock r H u)) := by
    dsimp only [seen]
    rw [initial_physical_components r H S delay ord scan walk]
    rw [funext (graph_members_ordinary_block r H ∅ delay (labelOrder scan) (graphWalk r H walk) n (n+1) none)]
  have law : (wordReferenceLaw r H S delay ord scan walk f h p p1.le α : Measure ℝ)=P.map value := by
    dsimp only [wordReferenceLaw,value]
    rw [eq]
    rfl
  rw [law,map_measureReal_apply (measurable_of_countable _) ma]
end GTAll.Service
