import GTAll.ClockExpectation

namespace GTAll.Clocks

open GTAll.Rows

/-- First two binomial factorial moments, with any real offset in the payoff. -/
theorem factorial_payoffs (p : ℝ) (j : ℕ) (x : ℝ) :
    bin p j (fun k => x+(k:ℝ))=x+j*p ∧
      bin p j (fun k => (x+(k:ℝ))*(x+k-1))=x*(x-1)+2*x*j*p+j*(j-1)*p^2 := by
  induction j generalizing x with
  | zero => simp [bin]
  | succ j ih =>
    have e (k : ℕ) : x+((k+1:ℕ):ℝ)=(x+1)+(k:ℝ) := by push_cast; ring
    simp only [bin]
    simp_rw [e]
    rw [(ih x).1,(ih (x+1)).1,(ih x).2,(ih (x+1)).2]
    push_cast; constructor <;> ring

/-- Pointwise loss before truncating a positive threshold. The factorial
    term pays for two or more original clock hits. -/
theorem loss_envelope {j x r : ℕ} (le : x≤j) (positive : 0<r) :
    let Y := if x<r then (j:ℝ)-x else 0
    ((j:ℝ)-Y)^2 ≤ (j:ℝ)^2*(if r=1 then (x:ℝ) else 0)+x+
      (j:ℝ)^2*((x:ℝ)*(x-1))/2 := by
  dsimp only
  by_cases zero : x=0
  · subst x; simp [positive]
  by_cases one : x=1
  · subst x
    by_cases r1 : r=1
    · subst r; simp
    · have h : 1<r := by omega
      simp [h,r1]
  have big : (2:ℝ)≤x := by exact_mod_cast (show 2≤x by omega)
  have fac : 2≤(x:ℝ)*(x-1) := by nlinarith [mul_nonneg (sub_nonneg.mpr big) (show 0≤(x:ℝ)+1 by positivity)]
  have dom : (j:ℝ)^2≤(j:ℝ)^2*((x:ℝ)*(x-1))/2 := by nlinarith [mul_nonneg (sq_nonneg (j:ℝ)) (sub_nonneg.mpr fac)]
  have a : 0≤(j:ℝ)^2*(if r=1 then (x:ℝ) else 0) := by split_ifs <;> positivity
  by_cases h : x<r
  · simp only [if_pos h,sub_sub_cancel]; nlinarith [show (x:ℝ)^2≤(j:ℝ)^2 by
      exact sq_le_sq' (by linarith [(Nat.cast_nonneg x : (0:ℝ)≤x),(Nat.cast_nonneg j : (0:ℝ)≤j)]) (by exact_mod_cast le)]
  · simp only [if_neg h,sub_zero]; linarith [Nat.cast_nonneg (α:=ℝ) x]

end GTAll.Clocks
