import GTAll.DeadlineMeasurableWindow

namespace GTAll.Service
open Finset
variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]

/-- The path at any time reads durations only at nonordinary vertices.
Ordinary coordinates can therefore be present in the iid calendar vector
without altering any service time, counter, or time-stamped parent history. -/
theorem full_state_outside_durations (M : Model V C) (order : List (C × V)) (b : Edges V)
    (d e : V → ℝ) (same : ∀ v∈M.slow,d v=e v) (τ : ℝ) :
    fullState (withDelay M d) order b τ=fullState (withDelay M e) order b τ := by
  let A := through (withCaps M (Fintype.card V) (Fintype.card V+1)) τ
  have cal (s : State V C) :
      calendar M.slow M.seed ∅ M.threshold d b s.history=calendar M.slow M.seed ∅ M.threshold e b s.history := by
    unfold calendar
    apply biUnion_congr rfl
    intro v _
    by_cases slow : v∈M.slow
    · simp only [proposal,same v slow]
    · simp only [proposal,slow,false_and,if_false]
  have wins (s : State V C) : winner (withDelay A d) ∅ b s=winner (withDelay A e) ∅ b s := by
    dsimp only [winner,withDelay,A,through,withCaps]
    rw [cal]
  have upd (s : State V C) : next (withDelay A d) ∅ ∅ b s=next (withDelay A e) ∅ ∅ b s := by
    unfold next
    rw [wins]
    rfl
  have all (f : ℕ) (s : State V C) :
      bundles (withDelay A d) ∅ ∅ b f s=bundles (withDelay A e) ∅ ∅ b f s := by
    induction f generalizing s with
    | zero => rfl
    | succ f ih =>
      simp only [bundles,upd s]
      split
      · rfl
      · exact congrArg (List.cons _) (ih _)
  exact congrArg (fun qs : List (Bundle V C) => qs.foldl (appendBundle M) (initial order ∅))
    (all (Fintype.card V+1) (initial order ∅))

end GTAll.Service
