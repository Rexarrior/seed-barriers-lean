import GTAll.DeadlinePolicyDepth

namespace GTAll.Service
open Finset GTAll.Clocks
open Classical
variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]

omit [Fintype V] in
/-- Changing numerical lifetimes in the model preserves the whole finite policy
tree, including terminal branches and both resource tests. -/
theorem graph_policy_duration_free (M : Model V C) (d : V → ℝ) (b : Edges V)
    (n k : ℕ) (e : Fin n ↪ V) (s : State V C) :
    graphCalendarPolicy (withDelay M d) b n k e s=graphCalendarPolicy M b n k e s := by
  induction n generalizing k s with
  | zero => rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [graphCalendarPolicy,graphCalendarPolicy]
      simp only [show policyActive (withDelay M d) b e s=policyActive M b e s from rfl,
        show (withDelay M d).massCap=M.massCap from rfl,show (withDelay M d).serviceCap=M.serviceCap from rfl]
      split
      · rename_i ok
        congr 1
        funext j
        exact ih k _ _
      · rfl

omit [Fintype V] in
/-- Each branch depth is bounded by the original maximum outside index. -/
theorem policy_depth_le_horizon (M : Model V C) (b : Edges V) (n k : ℕ)
    (e : Fin n ↪ V) (s : State V C) :
    let p := graphCalendarPolicy M b n k e s
    ∀ l : p.Leaf,(p.branch l).1≤k := by
  induction n generalizing k s with
  | zero => dsimp only; intro _; exact Nat.zero_le _
  | succ n ih =>
    cases k with
    | zero => dsimp only; intro _; exact le_rfl
    | succ k =>
      dsimp only
      generalize eq : graphCalendarPolicy M b (n+1) (k+1) e s=p
      rw [graphCalendarPolicy] at eq
      split at eq
      · subst p; rintro ⟨j,l⟩; exact Nat.succ_le_succ (ih k _ _ l)
      · subst p; intro _; exact Nat.zero_le _

end GTAll.Service
