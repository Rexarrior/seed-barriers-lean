import GTAll.QueueGraphPowerIdentities
import GTAll.QueueOriginalSeedWord

namespace GTAll.Service
open Finset GTAll.Quenched GTAll.Clocks GTAll.Revealment
open Classical
variable {n : ℕ}
local instance (priority := 2000) queueGraphOriginalFinEq : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq

/-- The actual one-copy physical word, with seed-dependent revelation order.
The input contains the true free edges and exactly one independent completion
bit per array cell. -/
noncomputable def earlyGraphWord (r : Fin n → ℕ) (H : SimpleGraph {v // r v=1})
    [DecidableEq H.ConnectedComponent] (S : Finset (Fin n)) (delay : Fin n → ℝ) (ord scan : Equiv.Perm (Fin n))
    (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n)) (f : ℕ) :
    (↥(randomEdges (univ.filter (fun v => 2≤r v))) ⊕ PhysicalCell (Fin n) f (Fintype.card (Fin n)) → Bool) →
      PhysicalCell (Fin n) f (Fintype.card (Fin n)) → Bool :=
  let M := graphModel r H S delay (labelOrder scan) (graphWalk r H walk) n (n+1) none
  let D := randomEdges M.slow
  fun x => physicalWord M (liftFree D (fun e => x (.inl e))) f (Fintype.card (Fin n))
    (initial (graphInitial r H S (labelOrder ord)) ∅) (fun i => x (.inr i))

/-- The manuscript's full untruncated supremum on the physical graph for
given seed budget, durations, original free edges and completion bits. -/
noncomputable def earlyGraphSupremum (r : Fin n → ℕ) (H : SimpleGraph {v // r v=1})
    [DecidableEq H.ConnectedComponent] (S : Finset (Fin n)) (delay : Fin n → ℝ) (ord scan : Equiv.Perm (Fin n))
    (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n)) (f k : ℕ) (p : ℝ)
    (x : ↥(randomEdges (univ.filter (fun v => 2≤r v))) ⊕ PhysicalCell (Fin n) f (Fintype.card (Fin n)) → Bool) : ℝ :=
  let M := graphModel r H S delay (labelOrder scan) (graphWalk r H walk) n (n+1) none
  let ρ (h : ℕ) := retainedMass (1+p*ordinaryPower H 2) ((ordinaryPower H 2/n)*k) (p^2*ordinaryPower H 3) h
  physicalQueueRemainder M (graphInitial r H S (labelOrder ord)) f p ((k:ℝ)*M.slow.card/n) ρ
    (earlyGraphWord r H S delay ord scan walk f x)

/-- The rank at which the same physical graph word is cut off in the proof. -/
noncomputable def earlyGraphRank (r : Fin n → ℕ) (H : SimpleGraph {v // r v=1})
    [DecidableEq H.ConnectedComponent] (S : Finset (Fin n)) (delay : Fin n → ℝ) (ord scan : Equiv.Perm (Fin n))
    (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n)) (f : ℕ)
    (x : ↥(randomEdges (univ.filter (fun v => 2≤r v))) ⊕ PhysicalCell (Fin n) f (Fintype.card (Fin n)) → Bool) : ℕ :=
  let M := graphModel r H S delay (labelOrder scan) (graphWalk r H walk) n (n+1) none
  terminalWordRank M (graphInitial r H S (labelOrder ord)) f (earlyGraphWord r H S delay ord scan walk f x)

end GTAll.Service
