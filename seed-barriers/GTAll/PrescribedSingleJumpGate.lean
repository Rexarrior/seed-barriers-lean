import GTAll.PathMesh
namespace GTAll.Path
open Classical

/-- Any nondecreasing single-jump observation starting at zero is a
threshold gate on a discrete mesh, including endpoint hits and empty cells. -/
theorem discrete_gate_of_step (Y : ℕ → ℝ) (N : ℕ) (zero : Y 0=0) (mono : Monotone Y)
    (two : ∀ k,k≤N → Y k=0 ∨ Y k=Y N) : ∃ g,∀ k,k≤N → Y k=if g<k then Y N else 0 := by
  by_cases existsHit : ∃ k,Y k≠0
  · let j := Nat.find existsHit
    have hj : Y j≠0 := Nat.find_spec existsHit
    have nonzero : j≠0 := fun h => hj (h ▸ zero)
    refine ⟨j-1,?_⟩
    intro k hk
    by_cases before : k<j
    · rw [if_neg (by omega : ¬j-1<k)]
      exact not_not.mp fun neq => (not_le_of_gt before) (Nat.find_min' existsHit neq)
    · rw [if_pos (by omega : j-1<k)]
      have positive : 0<Y j := lt_of_le_of_ne (zero ▸ mono (Nat.zero_le j)) (Ne.symm hj)
      exact (two k hk).resolve_left (ne_of_gt (positive.trans_le (mono (Nat.le_of_not_gt before))))
  · refine ⟨N,?_⟩
    intro k hk
    rw [if_neg (Nat.not_lt.mpr hk)]
    exact not_not.mp (fun neq => existsHit ⟨k,neq⟩)
end GTAll.Path
