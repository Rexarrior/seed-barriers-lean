import GTAll.DeadlineProfileBridge
import GTAll.DeadlinePhysicalWordLaw

namespace GTAll.Service
open Finset GTAll.Quenched GTAll.Marks MeasureTheory
open Classical
variable {V C : Type*} [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C]

/-- At each fixed duration vector the physical graph's probability of failing
its reached-rank test is at most the unrestricted iid word's failure probability.
The private completions disappear from the left side. -/
theorem fixed_duration_rank_failure (M : Model V C) (g : Geometry M)
    (part : ∀ v,M.component v=none → v∈M.slow) (pos : ∀ v∈M.slow,0<M.threshold v)
    (order : List (C × V)) (uniq : (order.map Prod.snd).Nodup)
    (fixed : ∀ a∈order,M.component a.2=some a.1)
    (all : ∀ a∈order,∀ v,M.component v=some a.1 → (a.1,v)∈order) (scan : ∀ v,v∈M.scan)
    (f u cap : ℕ) (uf : u≤f) (nod : M.deadline=none) (mass : Fintype.card V≤M.massCap)
    (fuel : u≤M.serviceCap) (ψ : ℕ → ℝ) (a : ℝ) (floor : ∀ i<u,a<ψ i)
    (μ : Measure Bool) [IsProbabilityMeasure μ] :
    let I := PhysicalCell V f (Fintype.card V)
    let D := randomEdges M.slow
    (Measure.pi (fun _ : ↥D => μ)).real {b | ¬physicalRankTest M (liftFree D b) order f u cap ψ a}≤
      (Measure.pi (fun _ : I => μ)).real {w | ¬wordRankTest M order f u cap ψ a w} := by
  let n := Fintype.card V
  let I := PhysicalCell V f n
  let D := randomEdges M.slow
  let s := initial order (∅ : Finset C)
  let X := (↥D ⊕ I) → Bool
  let e (x : X) (k : ↥D) := x (.inl k)
  let F (x : X) := physicalWord M (liftFree D (e x)) f n s (fun k => x (.inr k))
  let P := Measure.pi (fun _ : ↥D ⊕ I => μ)
  let E := {b | ¬physicalRankTest M (liftFree D b) order f u cap ψ a}
  let A := {w | ¬wordRankTest M order f u cap ψ a w}
  have original : P.map e=Measure.pi (fun _ : ↥D => μ) := independent_subset μ (Function.Embedding.inl : ↥D ↪ (↥D ⊕ I))
  have word : P.map F=Measure.pi (fun _ : I => μ) := original_physical_word_law M g pos f order uniq fixed μ
  change (Measure.pi _).real E≤(Measure.pi _).real A
  rw [←original,←word,map_measureReal_apply (measurable_of_countable e) MeasurableSet.of_discrete,
    map_measureReal_apply (measurable_of_countable F) MeasurableSet.of_discrete]
  exact measureReal_mono (fun x h yes => h (physical_word_passes_ranks M g part pos order uniq fixed all scan
    (liftFree D (e x)) f u cap uf nod mass fuel ψ a floor (fun i => x (.inr i)) yes))

end GTAll.Service
