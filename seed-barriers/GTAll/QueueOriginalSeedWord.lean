import GTAll.QueueSeededProductTransfer
import GTAll.DeadlineSeedBudget

namespace GTAll.Service
open Finset MeasureTheory GTAll.Quenched GTAll.Clocks GTAll.Revealment
open Classical
variable {n : ℕ}
local instance (priority := 2000) wordSeedVertexEq : DecidableEq (Fin n) := (inferInstance : LinearOrder (Fin n)).toDecidableEq
local instance queueOriginalSeedWordSpace : MeasurableSpace (Finset (Fin n)) := ⊤
local instance queueOriginalSeedWordDiscrete : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩

/-- Joint law of the exact seed set and its own actual completed physical word
at every fixed environment and numerical duration vector. The seed set is
allowed to change the entire order in which original edges are inspected. -/
theorem original_seed_physical_word (k : ℕ) (hk : k≤n) (r : Fin n → ℕ) (H : SimpleGraph {v // r v=1})
    [DecidableEq H.ConnectedComponent] (delay : Fin n → ℝ) (ord scan : Equiv.Perm (Fin n))
    (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n)) (f : ℕ) (μ : Measure Bool) [IsProbabilityMeasure μ] :
    let M (S : Finset (Fin n)) := graphModel r H S delay (labelOrder scan) (graphWalk r H walk) n (n+1) none
    let I := PhysicalCell (Fin n) f (Fintype.card (Fin n))
    let D := randomEdges (M ∅).slow
    let P := Measure.pi (fun _ : ↥D ⊕ I => μ)
    let Q := Measure.pi (fun _ : I => μ)
    let σ := seeds k (by simpa only [Fintype.card_fin] using hk)
    let w (S : Finset (Fin n)) (x : (↥D ⊕ I) → Bool) :=
      physicalWord (M S) (liftFree D (fun e => x (.inl e))) f (Fintype.card (Fin n))
        (initial (graphInitial r H S (labelOrder ord)) ∅) (fun i => x (.inr i))
    (σ.prod P).map (fun x => (x.1,w x.1 x.2))=σ.prod Q := by
  let M (S : Finset (Fin n)) := graphModel r H S delay (labelOrder scan) (graphWalk r H walk) n (n+1) none
  let D := randomEdges (M ∅).slow
  let I := PhysicalCell (Fin n) f (Fintype.card (Fin n))
  let P := Measure.pi (fun _ : ↥D ⊕ I => μ)
  let Q := Measure.pi (fun _ : I => μ)
  let σ := seeds (V:=Fin n) k (by simpa only [Fintype.card_fin] using hk)
  let w (S : Finset (Fin n)) (x : ↥D ⊕ I → Bool) :=
    physicalWord (M S) (liftFree D (fun e => x (.inl e))) f (Fintype.card (Fin n))
      (initial (graphInitial r H S (labelOrder ord)) ∅) (fun i => x (.inr i))
  change (σ.prod P).map (fun x => (x.1,w x.1 x.2))=σ.prod Q
  refine original_seed_word_product σ P Q w ?_
  intro S
  have geo : Geometry (M S) := by
    constructor
    · intro v hv
      have ht : 2≤r v := (mem_filter.mp hv).2
      simp [M,graphModel,ordinaryComponent,show r v≠1 by omega]
    · intro c root v; simp [M,graphModel,graphWalk,labelOrder_covers]
    · intro c root; exact (labelOrder_unique (walk c root)).filter _
  refine original_physical_word_law (M S) geo (fun v hv => by
    have ht : 2≤r v := (mem_filter.mp hv).2
    change 0<r v
    omega) f (graphInitial r H S (labelOrder ord))
    (graph_initial_nodup r H S _ (labelOrder_unique ord)) ?_ μ
  rintro ⟨c,v⟩ mem
  exact ((graph_initial_mem r H S _ v c).mp mem).2.1

end GTAll.Service
