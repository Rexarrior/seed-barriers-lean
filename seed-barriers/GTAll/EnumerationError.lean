import GTAll.SimpleGraphLaw
import Mathlib.Data.Nat.Factorial.Basic

namespace GTAll.Enumeration

open Finset Set
variable {I : Type*} [Fintype I]

/-- Deterministic input to the simplicity expansion, including isolated vertices. -/
theorem descending_sum (d : I → ℕ) (Δ j : ℕ) (bound : ∀ i,d i≤Δ) :
    (∑ i,(d i).descFactorial (j+1))≤(∑ i,d i)*Δ^j := by
  rw [sum_mul]
  apply sum_le_sum; intro i _
  rw [Nat.descFactorial_succ]
  exact Nat.mul_le_mul (Nat.sub_le _ _) ((Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (bound i) _))

/-- Bound all three higher-order terms displayed in the paper. This arithmetic
    is independent of the enumeration theorem asserting the expansion itself. -/
theorem remainder_terms {L Δ m₂ m₃ : ℝ} (Lp : 0<L) (Dp : 1≤Δ)
    (m2 : m₂∈Icc 0 (L*Δ)) (m3 : m₃∈Icc 0 (L*Δ^2)) :
    m₂^4/L^5≤Δ^4/L ∧ m₂^2*m₃/L^4≤Δ^4/L ∧ m₃^2/L^3≤Δ^4/L ∧ Δ^3/L≤Δ^4/L := by
  have D0 : 0≤Δ := by linarith
  have A := pow_le_pow_left₀ m2.1 m2.2 4
  have B := mul_le_mul (pow_le_pow_left₀ m2.1 m2.2 2) m3.2 m3.1 (sq_nonneg _)
  have C := pow_le_pow_left₀ m3.1 m3.2 2
  have D := mul_le_mul_of_nonneg_left Dp (pow_nonneg D0 3)
  refine ⟨(div_le_div_of_nonneg_right A (by positivity)).trans_eq ?_,
    (div_le_div_of_nonneg_right B (by positivity)).trans_eq ?_,
    (div_le_div_of_nonneg_right C (by positivity)).trans_eq ?_,div_le_div_of_nonneg_right (by nlinarith) Lp.le⟩
  all_goals field_simp; ring

theorem residual_error_scale {n d Δ m : ℝ} (hn : 0<n) (hd : 0<d) (hD : 0≤Δ) (upper : Δ≤2*d)
    (exposed : 4*m≤n*d) :
    Δ^4/(n*d-2*m)≤32*(d^3/n) := by
  have total : 0<n*d := mul_pos hn hd
  have hL : n*d/2≤n*d-2*m := by linarith
  apply (div_le_div₀ (show 0≤(2*d)^4 by positivity) (pow_le_pow_left₀ hD upper 4) (by positivity : 0<n*d/2) hL).trans_eq
  field_simp; ring

end GTAll.Enumeration
