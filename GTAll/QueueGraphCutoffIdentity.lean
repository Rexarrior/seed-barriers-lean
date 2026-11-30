import GTAll.QueuePhysicalRemainder
import GTAll.QueueGraphProfile

namespace GTAll.Service
open Finset GTAll.Quenched GTAll.Clocks GTAll.Revealment
open Classical
variable {n : ℕ}
local instance (priority := 2000) physicalCutoffVertexEq : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq

/-- At the initial service state the entered components are precisely the
labelled components hit by this seed sample, for arbitrary frozen durations. -/
theorem initial_physical_components (r : Fin n → ℕ) (H : SimpleGraph {v // r v=1})
    [DecidableEq H.ConnectedComponent] (S : Finset (Fin n)) (delay : Fin n → ℝ) (ord scan : Equiv.Perm (Fin n))
    (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n)) :
    let M := graphModel r H ∅ delay (labelOrder scan) (graphWalk r H walk) n (n+1) none
    (initial (graphInitial r H S (labelOrder ord)) (∅ : Finset H.ConnectedComponent)).seen=
      univ.filter (fun c => S∈seedHit (members M c)) := by
  ext c
  rw [initially_seen_iff_seed]
  simp [seedHit,members,graphModel,Finset.Nonempty,Set.mem_setOf_eq,Finset.disjoint_left]

/-- The terminal rank used by the physical residual bound coincides pointwise
with the terminal rank used in the joint seed-and-edge overflow calculation. -/
theorem original_terminal_rank_identity (r : Fin n → ℕ) (H : SimpleGraph {v // r v=1})
    [DecidableEq H.ConnectedComponent] (S : Finset (Fin n)) (delay : Fin n → ℝ) (ord scan : Equiv.Perm (Fin n))
    (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n)) (f : ℕ)
    (w : PhysicalCell (Fin n) f (Fintype.card (Fin n)) → Bool) :
    let M (T : Finset (Fin n)) := graphModel r H T delay (labelOrder scan) (graphWalk r H walk) n (n+1) none
    let z (c : H.ConnectedComponent) := (members (M ∅) c).card
    let seeded := univ.filter (fun c => S∈seedHit (members (M ∅) c))
    terminalWordRank (M S) (graphInitial r H S (labelOrder ord)) f w=
      f+ordinaryMass z seeded f (wordColumns (M ∅) w) f := by
  dsimp only [terminalWordRank]
  rw [initial_physical_components r H S delay ord scan walk]
  rfl

end GTAll.Service
