import GTAll.ReferenceAllUnseededScales
import GTAll.DeadlineFixedDurationRank

namespace GTAll.Service
open Finset MeasureTheory GTAll.Quenched GTAll.Marks GTAll.Revealment
open Classical
variable {V C : Type*} [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C]

/-- Before any restriction to passage, bound the joint event that the scheduler
actually serves f outsiders and its total observed rank is small. Only original
free edge bits appear in the event and measure; delays and seeds may be frozen. -/
theorem observed_reached_shortfall (M : Model V C) (g : Geometry M)
    (part : ∀ v,M.component v=none → v∈M.slow) (pos : ∀ v∈M.slow,0<M.threshold v)
    (order : List (C × V)) (uniq : (order.map Prod.snd).Nodup)
    (fixed : ∀ a∈order,M.component a.2=some a.1)
    (all : ∀ a∈order,∀ v,M.component v=some a.1 → (a.1,v)∈order) (scan : ∀ v,v∈M.scan)
    (f : ℕ) {p e r : ℝ} (hp : 0<p) (h1 : p<1) (ep : 0<e) :
    let D := randomEdges M.slow
    let s := initial order ∅
    let z (c : C) := (members M c).card
    let qs (b : ↥D → Bool) := bundles M ∅ ∅ (liftFree D b) f s
    r+e≤p*f*(∑ c,(z c:ℝ)^2)-(p*f)^2*(∑ c,(z c:ℝ)^3)/2 →
      (Measure.pi (fun _ : ↥D => coin p h1.le)).real {b | (qs b).length=f ∧
        (((qs b).foldl (appendBundle M) s).history.length:ℝ)≤r}≤16*p*f*(∑ c,(z c:ℝ)^3)/e^2 := by
  intro D s z qs drift
  let I := PhysicalCell V f (Fintype.card V)
  let P := Measure.pi (fun _ : ↥D ⊕ I => coin p h1.le)
  let edge (x : (↥D ⊕ I) → Bool) (k : ↥D) := x (.inl k)
  let E := {b : ↥D → Bool | (qs b).length=f ∧ (((qs b).foldl (appendBundle M) s).history.length:ℝ)≤r}
  have law : P.map edge=Measure.pi (fun _ : ↥D => coin p h1.le) :=
    independent_subset _ (Function.Embedding.inl : ↥D ↪ (↥D ⊕ I))
  have price := actual_terminal_component_shortfall M g pos order uniq fixed f hp h1 ep drift (edge ⁻¹' E)
  change (Measure.pi _).real E≤_
  rw [←law,map_measureReal_apply (measurable_of_countable edge) MeasurableSet.of_discrete]
  apply (measureReal_mono ?_).trans price
  intro x hx
  have hit : (qs (edge x)).length=f := hx.1
  have mass := (physical_word_hybrid_counts M g part pos order uniq fixed all scan
    (liftFree D (edge x)) f (fun i => x (.inr i)) f le_rfl).2.1
  change ((qs (edge x)).foldl (appendBundle M) s).history.length=(qs (edge x)).length+
    ordinaryMass z s.seen f (wordColumns M (physicalWord M (liftFree D (edge x)) f (Fintype.card V) s (fun i => x (.inr i)))) (qs (edge x)).length at mass
  rw [hit] at mass
  exact ⟨hx,(Nat.cast_le.mpr mass.symm.le).trans hx.2⟩

end GTAll.Service
