import GTAll.ReferenceAllUnseeded
import GTAll.QueueOriginalModulus
import GTAll.QueuePhysicalRemainder

namespace GTAll.Service
open Finset MeasureTheory GTAll.Quenched GTAll.Marks GTAll.Revealment
open Classical
variable {V C : Type*} [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C]

/-- The lower-tail estimate for a passage-dependent comparison on a true
physical history. The small terminal word event is intersected with any
additional event on the graph, including reaching the outside rank. -/
theorem actual_terminal_component_shortfall (M : Model V C) (g : Geometry M)
    (pos : ∀ v∈M.slow,0<M.threshold v) (order : List (C × V)) (uniq : (order.map Prod.snd).Nodup)
    (fixed : ∀ a∈order,M.component a.2=some a.1) (f : ℕ) {p e r : ℝ} (hp : 0<p) (h1 : p<1) (ep : 0<e) :
    let n := Fintype.card V
    let z (c : C) := (members M c).card
    let s := initial order ∅
    let D := randomEdges M.slow
    let I := PhysicalCell V f n
    let P := Measure.pi (fun _ : ↥D ⊕ I => coin p h1.le)
    let W (x : (↥D ⊕ I) → Bool) := physicalWord M (liftFree D (fun j => x (.inl j))) f n s (fun j => x (.inr j))
    r+e≤p*f*(∑ c,(z c:ℝ)^2)-(p*f)^2*(∑ c,(z c:ℝ)^3)/2 →
    ∀ E : Set ((↥D ⊕ I) → Bool),
      P.real (E∩{x | (terminalWordRank M order f (W x):ℝ)≤r})≤16*p*f*(∑ c,(z c:ℝ)^3)/e^2 := by
  intro n z s D I P W drift E
  let A := (c : C) → Bits (Fin f × Fin (z c))
  let B := {U : A | (ordinaryMass z s.seen f U f:ℝ)≤r}
  let Q := Measure.pi (fun c => cube (fun _ : Fin f × Fin (z c) => p) (fun _ => ⟨hp,h1⟩))
  let U (x : (↥D ⊕ I) → Bool) := wordColumns M (W x)
  have eq : P.map U=Q := (original_physical_row_laws M g pos f order uniq fixed (coin p h1.le)).1
  have price := all_unseeded_terminal_lower_tail z s.seen f hp h1 ep drift
  apply (measureReal_mono (s₂:=U ⁻¹' B) ?_).trans
    ((map_measureReal_apply (μ:=P) (measurable_of_countable U) B.to_countable.measurableSet).symm.le.trans ?_)
  · intro x hx
    have cap := hx.2
    change ((f+ordinaryMass z s.seen f (U x) f:ℕ):ℝ)≤r at cap
    change (ordinaryMass z s.seen f (U x) f:ℝ)≤r
    exact (Nat.cast_le.mpr (Nat.le_add_left _ _)).trans cap
  · rw [eq]
    exact price

end GTAll.Service
