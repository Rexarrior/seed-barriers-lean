import GTAll.TwoBirthApprox
import GTAll.PathGrid

namespace GTAll.Quenched
open Finset

/-- The cross term with the centered mass remains explicit at a random
    service rank. Only the actual rank and the profile error require caps. -/
theorem rank_square_error {r ρ e Z R E : ℝ}
    (split : r=ρ+e+Z) (rank : |r|≤R) (profile : |e|≤E) :
    |r^2-ρ^2-2*ρ*Z|≤(2*R+E)*|e|+Z^2 := by
  have eq : r^2-ρ^2-2*ρ*Z=(2*r-e)*e+Z^2 := by rw [split]; ring
  rw [eq]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg (sq_nonneg Z)]
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have t := abs_sub (2*r) e
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at t
  linarith

/-- Exact finite-rank budget for replacing the threshold-two mean.
    M is the total population of threshold-two vertices and N the
    number of nonseed targets. The count offset remains explicit. -/
theorem two_birth_mean_replacement {p M N : ℝ} (pos : 0≤p) (top : p≤1)
    (nonneg : 0≤N) (le : N≤M) (r : ℕ) :
    |N*twoBirth p r-M*p^2*(r:ℝ)^2/2|≤
      N*((p*r)^3/3+p^2*r/2)+(M-N)*p^2*(r:ℝ)^2/2 := by
  have quad := two_birth_quadratic pos top r
  let a := p^2*(r:ℝ)^2/2
  have nn : 0≤a := by unfold a; positivity
  have nd : 0≤M-N := sub_nonneg.mpr le
  calc
    _ = |N*(twoBirth p r-a)-(M-N)*a| := by congr 1; dsimp [a]; ring
    _ ≤ |N*(twoBirth p r-a)|+|(M-N)*a| := abs_sub _ _
    _ = N*|twoBirth p r-a|+(M-N)*a := by
      rw [abs_mul,abs_of_nonneg nonneg,abs_of_nonneg (mul_nonneg nd nn)]
    _ ≤ _ := by
      have h := add_le_add_right (mul_le_mul_of_nonneg_left quad nonneg) ((M-N)*a)
      simpa only [a,mul_div_assoc,mul_assoc] using h

/-- The manuscript's queue residual decomposes at each realized hybrid
    rank into a seed-count error, threshold-two fluctuation, higher births,
    the exact binomial replacement cost, and the rank expansion cost. -/
theorem early_rank_queue_error {p M N k target b₂ b₃ ρ e Z h R E : ℝ}
    (pos : 0≤p) (top : p≤1) (N₀ : 0≤N) (NM : N≤M) (b₀ : 0≤b₃) (r : ℕ)
    (rEq : (r:ℝ)=ρ+e+Z) (rMax : |(r:ℝ)|≤R) (eMax : |e|≤E) :
    |(k+b₂+b₃-h)-(target+M*p^2*ρ^2/2-h)-M*p^2*ρ*Z|≤
      |k-target|+|b₂-N*twoBirth p r|+b₃+
      (N*((p*r)^3/3+p^2*r/2)+(M-N)*p^2*(r:ℝ)^2/2)+
      (M*p^2/2)*((2*R+E)*|e|+Z^2) := by
  let A := k-target
  let B := b₂-N*twoBirth p r
  let C := N*twoBirth p r-M*p^2*(r:ℝ)^2/2
  let D := M*p^2/2*((r:ℝ)^2-ρ^2-2*ρ*Z)
  have sum : (k+b₂+b₃-h)-(target+M*p^2*ρ^2/2-h)-M*p^2*ρ*Z=A+B+b₃+C+D := by
    dsimp [A,B,C,D]; ring
  have norm : |A+B+b₃+C+D|≤|A|+|B|+|b₃|+|C|+|D| := by
    linarith only [abs_add_le (A+B+b₃+C) D,abs_add_le (A+B+b₃) C,abs_add_le (A+B) b₃,abs_add_le A B]
  rw [sum]
  apply norm.trans
  have scale : 0≤M*p^2/2 := by have := N₀.trans NM; positivity
  have d := mul_le_mul_of_nonneg_left (rank_square_error rEq rMax eMax) scale
  rw [abs_of_nonneg b₀,show |D|=M*p^2/2*|(r:ℝ)^2-ρ^2-2*ρ*Z| by dsimp only [D]; rw [abs_mul,abs_of_nonneg scale]]
  exact add_le_add (add_le_add_left (two_birth_mean_replacement pos top N₀ NM r) _) d

end GTAll.Quenched
