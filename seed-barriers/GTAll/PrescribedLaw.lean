import GTAll.PrescribedMixture
import Mathlib.Data.Nat.Factorial.Cast

namespace GTAll.Prescribed
open GTAll.Rows

noncomputable def mass (n i : ℕ) (p : ℝ) : ℝ := (n.choose i : ℝ)*p^i*(1-p)^(n-i)

private theorem pascal (n j : ℕ) (hj : j ≤ n) (p : ℝ) :
    mass (n+1) (j+1) p = (1-p)*mass n (j+1) p+p*mass n j p := by
  rcases lt_or_eq_of_le hj with h | rfl
  · unfold mass; rw [Nat.choose_succ_succ,Nat.cast_add,Nat.add_sub_add_right,pow_succ p,
      show n-j=n-(j+1)+1 by omega,pow_succ (1-p)]; ring
  · simp [mass,pow_succ]; ring

/-- The payoff recurrence used for the response equals the exact Bernstein
    polynomial with binomial probabilities at each count. -/
theorem binomial_payoff (p : ℝ) (n : ℕ) (g : ℕ → ℝ) :
    bin p n g=∑ j ∈ Finset.range (n+1), mass n j p*g j := by
  induction n generalizing g with
  | zero => simp [bin,mass]
  | succ n ih =>
    rw [bin,ih,ih,Finset.sum_range_succ' (n := n+1) (f := fun j => mass (n+1) j p*g j)]
    have recur : ∀ j ∈ Finset.range (n+1), mass (n+1) (j+1) p*g (j+1) =
      (1-p)*(mass n (j+1) p*g (j+1))+p*(mass n j p*g (j+1)) := by
      intro j hj; rw [pascal _ _ (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]; ring
    rw [Finset.sum_congr rfl recur,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
    have shift : (∑ j ∈ Finset.range (n+1),mass n (j+1) p*g (j+1)) + mass n 0 p*g 0 =
        ∑ j ∈ Finset.range (n+1),mass n j p*g j := by
      rw [Finset.sum_range_succ (n := n), Finset.sum_range_succ' (n := n)]
      simp [mass]
    have zero : mass (n+1) 0 p=(1-p)*mass n 0 p := by simp [mass,pow_succ,mul_comm]
    rw [zero,← shift]; ring

theorem moment_as_factorial {ι : Type*} [Fintype ι] (degree : ι → ℕ) (d : ℝ)
    (pos : ∀ i,0 < degree i) (j : ℕ) :
    moment degree d j=mean (fun i => ((degree i).descFactorial (j+1) : ℝ))/d := by
  unfold moment weight mean
  rw [mul_div_assoc,div_eq_mul_inv,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have eq : (degree i).descFactorial (j+1) = degree i*(degree i-1).descFactorial j := by
    rcases Nat.exists_eq_succ_of_ne_zero (pos i).ne' with ⟨t,ht⟩
    rw [ht,Nat.succ_descFactorial_succ]; simp
  rw [eq,Nat.cast_mul]; ring

end GTAll.Prescribed
