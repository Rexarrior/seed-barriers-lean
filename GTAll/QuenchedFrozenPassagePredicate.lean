import GTAll.QuenchedOriginalPassageDisagreement
import GTAll.QuenchedFrozenRealization
namespace GTAll.Service
open Finset GTAll.Quenched GTAll.Marks GTAll.ERCenter
open scoped Classical
variable {n : ℕ}
local instance (priority := 2000) frozenHistoryEq : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq
set_option maxHeartbeats 3000000
attribute [local irreducible] closure bundles earlyGraphWord hybridQueue graphFromObservation

/-- Assertion about every service order for one pair of original observed
and unobserved graph coordinates. Keeping the dependent walk quantified
inside the predicate makes simultaneous transport of the observation exact. -/
def frozenPassagePredicate (r : Fin n → ℕ) (S : Finset (Fin n)) (delay : Fin n → ℝ)
    (ord scan : Equiv.Perm (Fin n)) (f m target : ℕ) (H : SimpleGraph (Ordinary r))
    (free : ↥(randomEdges (univ.filter (fun i => 2≤r i))) → Bool) : Prop :=
  ∀ (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n))
    (fill : PhysicalCell (Fin n) f (Fintype.card (Fin n)) → Bool),
    let M := graphModel r H S delay (labelOrder scan) (graphWalk r H walk) n (n+1) none
    let s := initial (graphInitial r H S (labelOrder ord)) (∅ : Finset H.ConnectedComponent)
    let word := earlyGraphWord r H S delay ord scan walk f (Sum.elim free fill)
    let Q := hybridQueue M.slow M.seed M.threshold (fun c => (members M c).card) s.seen (Fintype.card (Fin n)) f
      (wordColumns M word) (wordMarks word)
    let qs := bundles M ∅ ∅ (liftFree (randomEdges M.slow) free) f s
    let A := closure (graphFromObservation r H free) r S
    (¬((∀ j≤f,0<Q j) ↔ target≤A.card)) →
      (m<A.card ∧ A.card<target) ∨ (qs.length=f ∧ (qs.foldl (appendBundle M) s).history.length≤m)

/-- Transfer an arbitrary assertion of the frozen graph and its free-edge
assignment from every original complete graph tape. -/
theorem frozen_passage_transfer (r : Fin n → ℕ)
    (P : SimpleGraph (Ordinary r) → (↥(randomEdges (univ.filter (fun i => 2≤r i))) → Bool) → Prop)
    (holds : ∀ raw : Address n (Fin n) → Bool,P ((graph raw).induce {v | r v=1}) (fun e => raw (.inl e.val))) :
    ∀ H free,P H free := by
  intro H free
  obtain ⟨raw,obs,eq⟩ := realize_frozen_graph_and_free_bits n r H free
  exact obs ▸ (funext eq) ▸ holds raw
end GTAll.Service
