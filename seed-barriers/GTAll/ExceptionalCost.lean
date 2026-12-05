import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace GTAll.Energy

/-- Appendix A: after averaging over delays, the weighted exceptional
contribution for all coordinates is bounded by twice n squared times eta.
The cap failure bound for each forced coordinate is an explicit input. -/
theorem exceptionalCost
    {ι : Type*} (edges : Finset ι) (p η : ℝ) (n : ℕ) (fail : ι → ℝ)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hη : 0 ≤ η)
    (hcap : ∀ e ∈ edges, p * fail e ≤ η)
    (hcount : 2 * (edges.card : ℝ) ≤ (n : ℝ) ^ 2) :
    (∑ e ∈ edges, 4 * (p * (1 - p)) * fail e) ≤ 2 * (n : ℝ)^2 * η := by
  have hfac : 0 ≤ 4 * (1 - p) := by linarith
  calc
    _ ≤ ∑ _e ∈ edges, 4 * η := by
      apply Finset.sum_le_sum
      intro e he
      calc
        _ = (4 * (1 - p)) * (p * fail e) := by ring
        _ ≤ (4 * (1 - p)) * η := mul_le_mul_of_nonneg_left (hcap e he) hfac
        _ ≤ 4 * η := mul_le_mul_of_nonneg_right (by linarith) hη
    _ = (2 * (edges.card : ℝ)) * (2 * η) := by simp; ring
    _ ≤ (n : ℝ)^2 * (2 * η) := mul_le_mul_of_nonneg_right hcount (by linarith)
    _ = _ := by ring

#print axioms exceptionalCost
end GTAll.Energy
