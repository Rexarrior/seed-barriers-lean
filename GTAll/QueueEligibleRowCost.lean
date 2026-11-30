import GTAll.QueueActualCostScales

namespace GTAll.Quenched
open Real

/-- Replacing only eligible row counts in the frozen expectation by the original
population and seed budget, including the bias from seeded threshold-two rows. -/
theorem eligible_row_cost_bound {N T L n k p E e V : ℝ} (R : ℕ)
    (non : 0≤N) (_ln : 0≤L) (pn : 0≤p) (rn : N≤T) (pop : T≤n) (higher : L≤n)
    (miss : T-N≤k) (ep : 0≤E) (er : 0≤e) (vp : 0≤V) :
    sqrt (16*(N*(R.choose 2:ℝ)*p^2))+L*(R.choose 3:ℝ)*p^3+
        (N*((p*R)^3/3+p^2*R/2)+(T-N)*p^2*(R:ℝ)^2/2)+
        (T*p^2/2)*((2*R+E)*e+V)≤
    sqrt (16*n*(R:ℝ)^2*p^2)+n*(R:ℝ)^3*p^3+
        (n*((p*R)^3/3+p^2*R/2)+k*p^2*(R:ℝ)^2/2)+
        (n*p^2/2)*((2*R+E)*e+V) := by
  have nn := non.trans (rn.trans pop)
  have choose (j : ℕ) : (R.choose j:ℝ)≤(R:ℝ)^j := by exact_mod_cast Nat.choose_le_pow R j
  have square : 16*(N*(R.choose 2:ℝ)*p^2)≤16*n*(R:ℝ)^2*p^2 := by
    apply le_trans _ (le_of_eq (by ring : 16*(n*(R:ℝ)^2*p^2)=16*n*(R:ℝ)^2*p^2))
    gcongr
    · exact rn.trans pop
    · exact choose 2
  have high : L*(R.choose 3:ℝ)*p^3≤n*(R:ℝ)^3*p^3 :=
    mul_le_mul_of_nonneg_right (mul_le_mul higher (choose 3) (by positivity) nn) (pow_nonneg pn _)
  have repl := add_le_add (mul_le_mul_of_nonneg_right (rn.trans pop) (by positivity : 0≤(p*R)^3/3+p^2*R/2))
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right miss (sq_nonneg p))
      (sq_nonneg (R:ℝ))) (by norm_num : (0:ℝ)≤2))
  have fac := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right pop (sq_nonneg p)) (by norm_num : (0:ℝ)≤2)
  have rem := mul_le_mul_of_nonneg_right fac
    (add_nonneg (mul_nonneg (by positivity : 0≤2*(R:ℝ)+E) er) vp)
  exact add_le_add (add_le_add (add_le_add (sqrt_le_sqrt square) high) repl) rem

end GTAll.Quenched
