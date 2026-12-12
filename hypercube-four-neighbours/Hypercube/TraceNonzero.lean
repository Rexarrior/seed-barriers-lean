import Hypercube.TraceTime
import Mathlib.Data.Nat.Choose.Sum

/-! The closed form of the antipodal trace and the resulting diameter bound. -/
namespace Hypercube.RankTime

open Finset

private def weightedAlternatingChoose (d r : ℕ) : ℚ :=
  ∑ k ∈ range r, (d.choose k : ℚ) * (r - k : ℕ) * (-1 : ℚ) ^ k

private theorem weighted_succ (d r : ℕ) :
    weightedAlternatingChoose d (r + 1) = weightedAlternatingChoose d r +
      ∑ k ∈ range (r + 1), (-1 : ℚ) ^ k * d.choose k := by
  unfold weightedAlternatingChoose
  rw [sum_range_succ, sum_range_succ (f := fun k => (-1 : ℚ) ^ k * d.choose k)]
  rw [← add_assoc, ← sum_add_distrib]
  simp only [Nat.add_sub_cancel_left, Nat.cast_one, mul_one]
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    intro k hk
    have h : r + 1 - k = (r - k) + 1 := by
      have := mem_range.mp hk
      omega
    rw [h, Nat.cast_add, Nat.cast_one]
    ring
  · ring

private theorem alternating_prefix (n m : ℕ) :
    (∑ k ∈ range (m + 1), (-1 : ℚ) ^ k * (n + 1).choose k) =
      (-1 : ℚ) ^ m * n.choose m := by
  exact_mod_cast (Int.alternating_sum_range_choose_eq_choose (n := n) (m := m))

private theorem weighted_choose (n m : ℕ) :
    weightedAlternatingChoose (n + 2) (m + 1) = (-1 : ℚ) ^ m * n.choose m := by
  induction m with
  | zero => simp [weightedAlternatingChoose]
  | succ m ih =>
    rw [weighted_succ, ih, show n + 2 = (n + 1) + 1 by omega, alternating_prefix,
      Nat.choose_succ_succ, Nat.cast_add, pow_succ]
    ring

/-- The trace of the antipodal action on the rank parameter space. -/
theorem trace_antipodal_closed_form {d r : ℕ} (hr : 1 ≤ r) (hrd : r < d) :
    LinearMap.trace ℚ (Params d r) (antipodalOperator d r) =
      (-1 : ℚ) ^ (r - 1) * (d - 2).choose (r - 1) := by
  rw [trace_antipodal_by_size]
  calc
    _ = ∑ k ∈ range r, d.choose k • ((r - k) • ((-1 : ℚ) ^ k)) := by
      symm
      apply sum_subset (range_mono (by omega))
      intro k _ hkr
      have hk : r ≤ k := by simpa [mem_range] using hkr
      simp [Nat.sub_eq_zero_of_le hk]
    _ = weightedAlternatingChoose d r := by
      simp only [weightedAlternatingChoose, nsmul_eq_mul, mul_assoc]
    _ = _ := by
      simpa only [show d - 2 + 2 = d by omega, show r - 1 + 1 = r by omega] using
        weighted_choose (d - 2) (r - 1)

/-- The trace never vanishes at positive threshold strictly below the dimension. -/
theorem trace_antipodal_ne_zero {d r : ℕ} (hr : 1 ≤ r) (hrd : r < d) :
    LinearMap.trace ℚ (Params d r) (antipodalOperator d r) ≠ 0 := by
  rw [trace_antipodal_closed_form hr hrd]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (by
    exact_mod_cast (Nat.choose_ne_zero (show r - 1 ≤ d - 2 by omega)))

end Hypercube.RankTime

namespace Hypercube.TraceTime

open RankTime
open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube

/-- At the exact rank budget, completion takes at least the diameter whenever
the threshold is positive and strictly smaller than the dimension. -/
theorem diameter_le_of_exact_rank {d r n : ℕ} {A : Set (Vertex d)}
    (hr : 1 ≤ r) (hrd : r < d) (hD : r * A.ncard = D d r)
    (hFull : infectIter (hypercube d) r A n = Set.univ) : d ≤ n :=
  diameter_le_completion hD (trace_antipodal_ne_zero hr hrd) hFull

end Hypercube.TraceTime
