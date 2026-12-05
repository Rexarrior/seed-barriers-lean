import GTAll.ReferenceWordProbability
import GTAll.DeadlinePhysicalWordLaw
import GTAll.DeadlineOriginalGraphAtom
import GTAll.QueueGraphCutoffIdentity

namespace GTAll.Service
open Finset MeasureTheory GTAll.Quenched GTAll.Marks GTAll.Clocks GTAll.Revealment
open Classical
local instance (priority := 2000) fixedClockRefFinEq {n : ℕ} : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq
set_option maxHeartbeats 1100000
attribute [local irreducible] physicalWord ordinaryMass expectedMass members

/-- At any fixed numerical duration vector the completed field from the
actual capped deadline history has exactly the reference probability law
computed at zero durations. This is a law of the original edge/filler
coordinates, even for a seed that subsequently fails the mask. -/
theorem actual_capped_reference_independent_of_clock {n : ℕ} (r : Fin n → ℕ) (H : SimpleGraph (Ordinary r))
    [DecidableEq H.ConnectedComponent] (S : Finset (Fin n)) (ord scan : Equiv.Perm (Fin n))
    (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n)) (cap K h : ℕ) (τ α p : ℝ) (p1 : p≤1) (E : Fin n → ℝ) :
    let M := graphModel r H S (fun _ => 0) (labelOrder scan) (graphWalk r H walk) n (n+1) none
    let A := through (withDelay (withCaps M cap K) E) τ
    let order := graphInitial r H S (labelOrder ord)
    let s := initial order ∅
    let D := randomEdges M.slow
    let J := PhysicalCell (Fin n) K (Fintype.card (Fin n))
    let P := Measure.pi (fun _ : ↥D ⊕ J => coin p p1)
    let W (x : Bits (↥D ⊕ J)) := physicalWord A (liftFree D (fun i => x (.inl i))) K (Fintype.card (Fin n)) s (fun i => x (.inr i))
    P.map (fun x => α*((ordinaryMass (fun u => (members M u).card) s.seen K (wordColumns M (W x)) h:ℝ)-
      expectedMass M s.seen p h))=(wordReferenceLaw r H S (fun _ => 0) ord scan walk K h p p1 α : Measure ℝ) := by
  intro M A order s D J P W
  have geo : Geometry M := by
    constructor
    · intro v hv
      have ht : 2≤r v := (mem_filter.mp hv).2
      simp [M,graphModel,ordinaryComponent,show r v≠1 by omega]
    · intro c root v; simp [M,graphModel,graphWalk,labelOrder_covers]
    · intro c root; exact (labelOrder_unique (walk c root)).filter _
  have fixed : ∀ z∈order,M.component z.2=some z.1 := by
    rintro ⟨c,v⟩ hv
    exact ((graph_initial_mem r H S _ v c).mp hv).2.1
  have positive : ∀ i∈M.slow,0<M.threshold i := fun i hi => lt_of_lt_of_le (by decide : 0<2) (mem_filter.mp hi).2
  have uniq := graph_initial_nodup r H S _ (labelOrder_unique ord)
  let U (x : Bits (↥D ⊕ J)) := earlyGraphWord r H S (fun _ => 0) ord scan walk K x
  let Q := Measure.pi (fun _ : J => coin p p1)
  have WA : P.map W=Q := original_physical_word_law A ⟨geo.slow,geo.walk_mem,geo.walk_nodup⟩ positive K order uniq fixed _
  have UM : P.map U=Q := original_physical_word_law M geo positive K order uniq fixed _
  let seen := univ.filter (fun c => S∈seedHit (ordinaryBlock r H c))
  have hit : s.seen=seen := by
    have h := initial_physical_components r H S (fun _ => 0) ord scan walk
    simpa only [graph_members_ordinary_block] using h
  let post (y : Bits J) := α*((ordinaryMass (fun u => (members M u).card) seen K (wordColumns M y) h:ℝ)-expectedMass M seen p h)
  rw [hit]
  change P.map (post ∘ W)=P.map (post ∘ U)
  rw [←Measure.map_map (measurable_of_countable post) (measurable_of_countable W),WA,
      ←Measure.map_map (measurable_of_countable post) (measurable_of_countable U),UM]
end GTAll.Service
