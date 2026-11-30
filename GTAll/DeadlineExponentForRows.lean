import GTAll.DeadlineAllExponents

namespace GTAll.Quenched
open Finset Real

/-- Nonnegativity of the two variance budgets on arbitrary labelled rows,
before substituting the original heavy graph and component representations. -/
theorem deadline_row_variance_signs {C : Type*} [Fintype C] (z : C → ℕ) (u R N : ℕ) {p : ℝ} (hp : 0≤p) :
    0≤p*u*(∑ c,(z c:ℝ)^3) ∧ 0≤(N:ℝ)*(R.choose 2:ℝ)*p^2 :=
  ⟨mul_nonneg (mul_nonneg hp (Nat.cast_nonneg _)) (sum_nonneg (fun c _ => pow_nonneg (Nat.cast_nonneg (z c)) _)),
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (sq_nonneg _)⟩

end GTAll.Quenched
