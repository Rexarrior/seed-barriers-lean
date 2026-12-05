import GTAll.AllParentContraction
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.SpecialFunctions.Exp

namespace GTAll.Service
open Finset Real
open scoped Classical

/-- A single threshold at least three pays the paper's exponential
remainder, for every cap, every threshold and every nonnegative p. -/
theorem higher_threshold_gain_term (b r : ℕ) (hr : 3≤r) {p : ℝ} (pn : 0≤p) :
    ((b-1).choose (r-1):ℝ)*p^r≤p*((b:ℝ)*p)^2*exp (b*p)/2 := by
  let j := r-3
  have rid : r=j+3 := by dsimp only [j]; omega
  have mid : r-1=j+2 := by omega
  let x := (b:ℝ)*p
  have xn : 0≤x := mul_nonneg (Nat.cast_nonneg _) pn
  have large : 2*(j.factorial:ℝ)≤((j+2).factorial:ℝ) := by
    have h : 2*j.factorial≤(j+2).factorial := by
      rw [Nat.factorial_succ,Nat.factorial_succ]
      nlinarith only [Nat.factorial_pos j,Nat.zero_le j,Nat.zero_le (j^2*j.factorial),Nat.zero_le (j*j.factorial)]
    exact_mod_cast h
  have est := Real.pow_div_factorial_le_exp x xn j
  have fac : 0<(j.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos j
  have fac2 : 0<((j+2).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos (j+2)
  have num := (div_le_iff₀ fac).mp est
  have powbd : x^(j+2)/((j+2).factorial:ℝ)≤x^2*exp x/2 := by
    apply (div_le_iff₀ fac2).mpr
    rw [pow_add]
    have right := mul_le_mul_of_nonneg_left large (mul_nonneg (sq_nonneg x) (exp_nonneg x))
    nlinarith only [right,mul_le_mul_of_nonneg_right num (sq_nonneg x)]
  have base : (((b-1):ℕ):ℝ)≤b := by exact_mod_cast Nat.sub_le b 1
  have choose := (Nat.choose_le_pow_div (α:=ℝ) (j+2) (b-1)).trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) base (j+2)) fac2.le)
  rw [mid,rid]
  calc _ ≤ ((b:ℝ)^(j+2)/((j+2).factorial:ℝ))*p^(j+3) := mul_le_mul_of_nonneg_right choose (pow_nonneg pn _)
       _ = p*(x^(j+2)/((j+2).factorial:ℝ)) := by dsimp only [x]; rw [mul_pow,show j+3=j+2+1 by omega,pow_succ p]; ring
       _ ≤ _ := (mul_le_mul_of_nonneg_left powbd pn).trans_eq (by ring)

/-- The complete gain of the actual service model, retaining the exact
threshold-two count and all higher thresholds, without bounding their support. -/
theorem original_gain_upper {V C : Type*} [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C]
    (M : Model V C) (slow : ∀ v∈M.slow,2≤M.threshold v) {p : ℝ} (pn : 0≤p) :
    let b := M.massCap
    let n₂ := (M.slow.filter fun v => M.threshold v=2).card
    gain M p≤n₂*((b-1:ℕ):ℝ)*p^2+(Fintype.card V:ℝ)*p*((b:ℝ)*p)^2*exp (b*p)/2 := by
  intro b n₂
  let A := M.slow.filter fun v => M.threshold v=2
  let D := M.slow.filter fun v => M.threshold v≠2
  let f v := ((b-1).choose (M.threshold v-1):ℝ)*p^(M.threshold v)
  let v := p*((b:ℝ)*p)^2*exp (b*p)/2
  have vp : 0≤v := by dsimp [v]; positivity
  have add : (∑ i∈A,f i)+(∑ i∈D,f i)=gain M p := sum_filter_add_sum_filter_not _ _ _
  have low : (∑ i∈A,f i)=n₂*((b-1:ℕ):ℝ)*p^2 := by
    calc _ = ∑ _i∈A,((b-1:ℕ):ℝ)*p^2 := sum_congr rfl (fun i hi => by simp [f,(mem_filter.mp hi).2])
         _ = _ := by simp only [sum_const,nsmul_eq_mul]; change _=A.card*((b-1:ℕ):ℝ)*p^2; ring
  have high : (∑ i∈D,f i)≤D.card*v := by
    calc _ ≤ ∑ _i∈D,v := by
               apply sum_le_sum
               intro i h
               have mem := mem_filter.mp h
               have two := slow i mem.1
               exact higher_threshold_gain_term b (M.threshold i) (by omega) pn
         _ = _ := by simp
  have card : (D.card:ℝ)≤Fintype.card V := by exact_mod_cast D.card_le_univ
  rw [←add,low]
  exact add_le_add_left (high.trans ((mul_le_mul_of_nonneg_right card vp).trans_eq (by dsimp only [v]; ring))) _

end GTAll.Service
