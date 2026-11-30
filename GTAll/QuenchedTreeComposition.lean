import GTAll.DecisionTree
namespace GTAll.Revealment
open Finset
variable {ι α β : Type*} [DecidableEq ι]

def Tree.continueWith : Tree ι α → (α → Tree ι β) → Tree ι β
  | .stop x, next => next x
  | .query i child, next => .query i (fun v => (child v).continueWith next)

theorem continue_run (T : Tree ι α) (next : α → Tree ι β) (b : Bits ι) :
    (T.continueWith next).run b =
      ((T.run b).1 ∪ ((next (T.run b).2).run b).1,((next (T.run b).2).run b).2) := by
  induction T with
  | stop a => simp only [Tree.continueWith,Tree.run,empty_union,Prod.mk.eta]
  | query i child ih => simp only [Tree.continueWith,Tree.run,ih,insert_union]
end GTAll.Revealment
