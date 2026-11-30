import GTAll.QuenchedFrozenPassagePredicate
namespace GTAll.Service
open Finset GTAll.Quenched GTAll.Marks GTAll.ERCenter
open scoped Classical
variable {n : ℕ}
attribute [local instance 2000] frozenHistoryEq
set_option maxHeartbeats 3000000
attribute [local irreducible] closure bundles earlyGraphWord hybridQueue graphFromObservation

/-- Pathwise terminal-passage bound conditional on arbitrary frozen ordinary
data. Original free edges determine both the graph and the physical service
history; fillers are used solely to complete the word after stopping. -/
theorem frozen_terminal_queue_disagreement (r : Fin n → ℕ) (positive : ∀ v,0<r v)
    (H : SimpleGraph (Ordinary r)) (S : Finset (Fin n)) (delay : Fin n → ℝ) (delay0 : ∀ v,0≤delay v)
    (ord scan : Equiv.Perm (Fin n)) (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n))
    (f m target : ℕ) (room : f≤n) (apart : f+(univ.filter (fun v => r v=1)).card<target)
    (free : ↥(randomEdges (univ.filter (fun i => 2≤r i))) → Bool)
    (fill : PhysicalCell (Fin n) f (Fintype.card (Fin n)) → Bool) :
    let M := graphModel r H S delay (labelOrder scan) (graphWalk r H walk) n (n+1) none
    let s := initial (graphInitial r H S (labelOrder ord)) (∅ : Finset H.ConnectedComponent)
    let word := earlyGraphWord r H S delay ord scan walk f (Sum.elim free fill)
    let Q := hybridQueue M.slow M.seed M.threshold (fun c => (members M c).card) s.seen (Fintype.card (Fin n)) f
      (wordColumns M word) (wordMarks word)
    let qs := bundles M ∅ ∅ (liftFree (randomEdges M.slow) free) f s
    let A := closure (graphFromObservation r H free) r S
    (¬((∀ j≤f,0<Q j) ↔ target≤A.card)) →
      (m<A.card ∧ A.card<target) ∨ (qs.length=f ∧ (qs.foldl (appendBundle M) s).history.length≤m) := by
  have rawOK (raw : Address n (Fin n) → Bool) :
      frozenPassagePredicate r S delay ord scan f m target ((graph raw).induce {v | r v=1})
        (fun e => raw (.inl e.val)) := by
    intro w y M s word Q qs A diff
    have sameDec : (fun a b => Classical.propDecidable ((graph raw).Adj a b))=instDecidableRelAdjGraph raw :=
      Subsingleton.elim _ _
    have clos : A=closure (graph raw) r S := by
      dsimp only [A]
      rw [graphFromObservation_original r positive raw,sameDec]
    have ne : ¬((∀ j≤f,0<Q j) ↔ target≤(closure (graph raw) r S).card) := by
      rw [←clos]; exact diff
    have gen := original_terminal_queue_disagreement r positive raw S delay delay0 ord scan w f m target room apart y
    dsimp only at gen
    rw [clos]
    -- Expose only the two finite enumerations hidden under the component
    -- sums. Equality follows from subsingleton elimination for Fintype.
    run_tac Lean.Elab.Tactic.withMainContext do
      let actual ← Lean.Meta.getFVarFromUserName `gen
      let needed ← Lean.Meta.getFVarFromUserName `ne
      let lhs := (← Lean.Meta.inferType actual).bindingDomain!
      let rhs ← Lean.Meta.zetaDeltaFVars (← Lean.Meta.inferType needed) (← Lean.getLCtx).getFVarIds
      let findInst := fun (t : Lean.Expr) => t.find? (fun e => e.getAppFn.isConstOf ``SimpleGraph.instFintypeConnectedComponent)
      let some x := findInst lhs | throwError "Missing original component enumeration"
      let some y := findInst rhs | throwError "Missing observed component enumeration"
      let eq ← Lean.Meta.mkAppM ``Subsingleton.elim #[x,y]
      let goal ← Lean.Elab.Tactic.getMainGoal
      let rewritten ← goal.rewrite (← Lean.Meta.inferType actual) eq
      let replaced ← goal.replaceLocalDecl actual.fvarId! rewritten.eNew rewritten.eqProof
      Lean.Elab.Tactic.replaceMainGoal (replaced.mvarId :: rewritten.mvarIds)
    exact gen ne
  exact frozen_passage_transfer r (frozenPassagePredicate r S delay ord scan f m target) rawOK H free walk fill
end GTAll.Service
