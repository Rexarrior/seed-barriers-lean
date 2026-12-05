import PrescribedFace.ThreeResidues
import PrescribedFace.EightBound
import PrescribedFace.EvenBases
import PrescribedFace.FourBases
namespace Hypercube.PrescribedFace

private theorem L_step (n : ℕ) : L (n+8) = L n + 6*n + 39 := by
  have two (j : ℕ) : (j+1).choose 2 = j.choose 2 + j := by rw [Nat.choose_succ_succ]; simp [add_comm]
  unfold L
  rw [show n+8 = n+1+1+1+1+1+1+1+1 by omega]
  simp only [two]
  omega

private def slack (n : ℕ) := if n%8 = 1 ∨ n%8 = 2 then 1 else 0

private theorem upper_four (n : ℕ) (hn : 3 ≤ n) : H 4 n 3 ≤ L n + slack n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n ≤ 10
    · interval_cases n
      · exact Base4_3_3.upper
      · exact base4_even
      · exact Base4_5_3.upper
      · exact base6_even
      · exact Base4_7_3.upper
      · exact base8_even
      · exact Base4_9_3.upper
      · exact base10_even
    · obtain ⟨m,rfl⟩ : ∃ m, n=m+8 := ⟨n-8,by omega⟩
      have h := eight_bound m
      have h₁ := (three_far m (by omega)).upper
      have h₂ := ih m (by omega) (by omega)
      rw [L_step,show slack (m+8) = slack m by simp [slack]]
      omega

theorem classification_four (h₀ : H 4 0 3 = 7) (h₁ : H 4 1 3 = 7) (h₂ : H 4 2 3 = 11) :
    FourStatement := by
  refine ⟨?_,h₀,h₁,h₂⟩
  intro n hn
  have h := upper_four n hn
  have lo := four_lower n
  unfold slack at h
  refine ⟨lo,by split at h <;> omega,?_⟩
  intro hm
  simp at hm
  split at h <;> omega
end Hypercube.PrescribedFace
