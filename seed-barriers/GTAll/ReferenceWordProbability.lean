import GTAll.ReferenceCanonicalGraphLaw

namespace GTAll.Service
open Finset MeasureTheory GTAll.Quenched GTAll.Marks GTAll.GaussianLimit GTAll.Revealment GTAll.Path
open Classical
local instance (priority := 2000) wordProbabilityEq {n : ℕ} : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq

/-- Probability law of the normalized physical reference at a frozen
environment, exact seeds and delays. Unrevealed original bits and private
completion cells have the original Bernoulli parameter. -/
noncomputable def wordReferenceLaw {n : ℕ} (r : Fin n → ℕ) (H : SimpleGraph {v // r v=1})
    [DecidableEq H.ConnectedComponent] (S : Finset (Fin n)) (delay : Fin n → ℝ) (ord scan : Equiv.Perm (Fin n))
    (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n)) (f h : ℕ) (p : ℝ) (p1 : p≤1) (α : ℝ) :
    ProbabilityMeasure ℝ :=
  let M := graphModel r H S delay (labelOrder scan) (graphWalk r H walk) n (n+1) none
  let seen := univ.filter (fun u => S∈seedHit (ordinaryBlock r H u))
  let I := PhysicalCell (Fin n) f (Fintype.card (Fin n))
  let P := Measure.pi (fun _ : ↥(randomEdges M.slow) ⊕ I => coin p p1)
  let value x := α*((ordinaryMass (fun u => (members M u).card) seen f (wordColumns M (earlyGraphWord r H S delay ord scan walk f x)) h:ℝ)-
    expectedMass M seen p h)
  ⟨P.map value,isProbabilityMeasure_map (measurable_of_countable _).aemeasurable⟩

theorem word_reference_canonical {n : ℕ} (r : Fin n → ℕ) (H : SimpleGraph {v // r v=1})
    [DecidableEq H.ConnectedComponent] (S : Finset (Fin n)) (delay : Fin n → ℝ) (ord scan : Equiv.Perm (Fin n))
    (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n)) (f h : ℕ) (room : h≤f)
    {p : ℝ} (hp : 0<p) (p1 : p<1) (α : ℝ) :
    let Z (u : H.ConnectedComponent) := (ordinaryBlock r H u).card
    let hit := univ.filter (fun u => S∈seedHit (ordinaryBlock r H u))
    let miss (u : H.ConnectedComponent) := (1-p)^(h*Z u)
    let bit (u : H.ConnectedComponent) := coin (1-miss u) (sub_le_self _ (pow_nonneg (sub_nonneg.mpr p1.le) _))
    let a (u : H.ConnectedComponent) := if u∈hit then 0 else α*Z u
    (wordReferenceLaw r H S delay ord scan walk f h p p1.le α : Measure ℝ)=(Measure.pi bit).map (weightedBernoulli bit a) :=
  original_graph_reference_law r H S delay ord scan walk f h room hp p1 α

end GTAll.Service
