import GTAll.QueuePhysicalWordCoordinates
import GTAll.QueueGraphFrozenObservable

namespace GTAll.Service
open Finset GTAll.Quenched GTAll.Revealment GTAll.Marks
open Classical
variable {n : ℕ}
local instance (priority := 2000) originalWordGraphFinEq : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq

/-- On every realization of the original irreflexive graph the actual array
used by the queue bound equals its physical word on that graph, cell for cell.
Dummy diagonal addresses in the Bernoulli product can have either value. -/
theorem early_word_on_full_graph (r : Fin n → ℕ) (H : SimpleGraph {v // r v=1})
    [DecidableEq H.ConnectedComponent] (S : Finset (Fin n)) (delay : Fin n → ℝ) (ord scan : Equiv.Perm (Fin n))
    (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n)) (f N : ℕ) (raw : Address N (Fin n) → Bool)
    (fill : PhysicalCell (Fin n) f (Fintype.card (Fin n)) → Bool) :
    let M := graphModel r H S delay (labelOrder scan) (graphWalk r H walk) n (n+1) none
    let D := randomEdges M.slow
    let a (e : Sym2 (Fin n)) := if e.IsDiag then false else raw (.inl e)
    earlyGraphWord r H S delay ord scan walk f (Sum.elim (fun e : ↥D => raw (.inl e.val)) fill)=
      physicalWord M a f (Fintype.card (Fin n)) (initial (graphInitial r H S (labelOrder ord)) ∅) fill := by
  let M := graphModel r H S delay (labelOrder scan) (graphWalk r H walk) n (n+1) none
  let D := randomEdges M.slow
  let b := liftFree D (fun e => raw (.inl e.val))
  let a (e : Sym2 (Fin n)) := if e.IsDiag then false else raw (.inl e)
  have geo : Geometry M := by
    constructor
    · intro v hv
      have ht : 2≤r v := (mem_filter.mp hv).2
      simp [M,graphModel,ordinaryComponent,show r v≠1 by omega]
    · intro c root v; simp [M,graphModel,graphWalk,labelOrder_covers]
    · intro c root; exact (labelOrder_unique (walk c root)).filter _
  have same (e : Sym2 (Fin n)) (he : e∈D) : b e=a e := by
    simp [b,a,liftFree,he,(mem_filter.mp he).2.1]
  have diag (v : Fin n) : b s(v,v)=a s(v,v) := by
    have hv : s(v,v)∉D := fun h => (mem_filter.mp h).2.1 (Sym2.mk_isDiag_iff.mpr rfl)
    simp [b,a,liftFree,hv,Sym2.mk_isDiag_iff]
  exact physical_word_original_coordinates M geo b a same diag f _ _ fill

end GTAll.Service
