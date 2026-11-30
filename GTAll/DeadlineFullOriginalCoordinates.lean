import GTAll.DeadlineMeasurableWindow

namespace GTAll.Service
open Finset GTAll.Revealment
variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]

/-- At every real time, the complete state (including its service counter
and full within-component history) is unchanged by restricting the original
graph bits to the unrevealed off-diagonal edge coordinates. -/
theorem full_state_on_free_edges (M : Model V C) (g : Geometry M) (order : List (C × V))
    (a : Edges V) (τ : ℝ) :
    fullState M order (liftFree (randomEdges M.slow) (fun e => a e.val)) τ=fullState M order a τ := by
  let A := through (withCaps M (Fintype.card V) (Fintype.card V+1)) τ
  have geo : Geometry A := ⟨g.slow,g.walk_mem,g.walk_nodup⟩
  apply congrArg (fun l : List (Bundle V C) => l.foldl (appendBundle M) (initial order ∅))
  apply bundles_on_original_coordinates A geo
  intro e he
  change e∈randomEdges M.slow at he
  simp [liftFree,he]

/-- The same restriction identity uniformly for every frozen vector of
physical durations. -/
theorem full_delayed_state_on_free_edges (M : Model V C) (g : Geometry M)
    (order : List (C × V)) (d : V → ℝ) (a : Edges V) (τ : ℝ) :
    fullState (withDelay M d) order (liftFree (randomEdges M.slow) (fun e => a e.val)) τ=
      fullState (withDelay M d) order a τ :=
  full_state_on_free_edges (withDelay M d) ⟨g.slow,g.walk_mem,g.walk_nodup⟩ order a τ

end GTAll.Service
