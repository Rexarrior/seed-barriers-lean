import PrescribedFace.ThreeResidues
import PrescribedFace.Codimension
/-! Induction in the codimension. The separate (1,6) start prevents the extra
seed at (1,3) from propagating into the next codimension. -/
namespace Hypercube.PrescribedFace
private def raw (n k : ℕ) := (k*n + k*(k+3)/2 + 2)/3

private theorem raw_step (n k : ℕ) : raw n (k+3) = raw n k + (n+k+3) := by
  unfold raw
  rw [show (k+3)*(k+3+3) = k*(k+3)+2*(3*k+9) by ring, Nat.add_mul]
  omega

private theorem large_upper (n k : ℕ) (hk : 3 ≤ k) (except : ¬(n = 1 ∧ k = 3)) :
    H 3 n k ≤ raw n k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases small : k < 6
    · interval_cases k
      · have nh : n ≠ 1 := fun e => except ⟨e,rfl⟩
        have h := (three_far n nh).upper
        change _ ≤ (3*n+9+2)/3
        omega
      · exact upper4 n
      · exact upper5 n
    · obtain ⟨j,rfl⟩ : ∃ j, k = j+3 := ⟨k-3,by omega⟩
      by_cases bad : n = 1 ∧ j = 3
      · obtain ⟨rfl,rfl⟩ := bad
        exact Base3_1_6.upper
      · have h₀ := ih j (by omega) (by omega) bad
        have h₁ := (three_far (n+j) (by omega)).upper
        rw [raw_step]
        exact (codimension_step 3 n j 3).trans (Nat.add_le_add h₀ h₁)

theorem classification_three (exception : H 3 1 3 = 5) : ThreeStatement := by
  refine ⟨?_,far_placement⟩
  intro n k
  match k with
  | 0 => exact H_zero_codim 3 n
  | 1 => exact Nat.le_antisymm (upper1 n) (three_one_lower n)
  | 2 => exact Nat.le_antisymm (upper2 n) (three_two_lower n)
  | j+3 =>
    by_cases bad : n = 1 ∧ j = 0
    · obtain ⟨rfl,rfl⟩ := bad
      exact exception
    · simp only [threeValue,if_neg bad]
      exact Nat.le_antisymm (large_upper n (j+3) (by omega) (by omega)) (three_lower _ _)
end Hypercube.PrescribedFace
