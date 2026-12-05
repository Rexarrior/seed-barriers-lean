import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.Basic
import GTAll.DeadlineStationaryCurve

namespace GTAll.ERCenter
open Finset Complex

private theorem imaginary_taylor {u : ℝ} (h : |u|≤1) :
    ‖Complex.exp ((u:ℂ)*I)-(1+(u:ℂ)*I-(u:ℂ)^2/2)‖≤|u|^3 := by
  let z : ℂ := (u:ℂ)*I
  have norm : ‖z‖=|u| := by simp [z]
  have exp := Complex.exp_bound (n:=3) (norm.le.trans h) (by decide)
  have eq : (∑ i∈range 3,z^i/i.factorial)=1+(u:ℂ)*I-(u:ℂ)^2/2 := by
    simp only [sum_range_succ,sum_range_zero,zero_add,pow_zero,pow_one,Nat.factorial_zero,Nat.factorial_one,
      Nat.cast_one,div_one,Nat.factorial_succ,Nat.cast_mul,Nat.cast_ofNat]
    dsimp only [z]
    rw [mul_pow,Complex.I_sq]
    ring
  rw [eq,norm] at exp
  apply exp.trans
  apply mul_le_of_le_one_right (pow_nonneg (abs_nonneg _) _)
  norm_num [Nat.factorial]

/-- Third-order characteristic-function remainder of one centered Bernoulli
summand, paid by the largest normalized atom times its variance. Applies both
to the annealed marking rows and the fixed component-hit rows. -/
theorem centered_bernoulli_expansion {p u : ℝ} (hp : 0≤p) (p1 : p≤1) (small : |u|≤1) :
    ‖(1-(p:ℂ))*Complex.exp (((-p*u:ℝ):ℂ)*I)+(p:ℂ)*Complex.exp ((((1-p)*u:ℝ):ℂ)*I)-
       (1-(p:ℂ)*(1-(p:ℂ))*(u:ℂ)^2/2)‖≤p*(1-p)*|u|^3 := by
  let a := -p*u
  let b := (1-p)*u
  let T (s : ℝ) := 1+(s:ℂ)*I-(s:ℂ)^2/2
  have q : 0≤1-p := sub_nonneg.mpr p1
  have q1 : 1-p≤1 := sub_le_self _ hp
  have an : |a|=p*|u| := by simp [a,abs_mul,abs_of_nonneg hp]
  have bn : |b|=(1-p)*|u| := by simp [b,abs_mul,abs_of_nonneg q]
  have sa := an.le.trans (mul_le_mul p1 small (abs_nonneg _) zero_le_one |>.trans_eq (one_mul _))
  have sb := bn.le.trans (mul_le_mul q1 small (abs_nonneg _) zero_le_one |>.trans_eq (one_mul _))
  have ar := imaginary_taylor sa
  have br := imaginary_taylor sb
  let E (s : ℝ) := Complex.exp ((s:ℂ)*I)-T s
  have mix : (1-(p:ℂ))*Complex.exp ((a:ℂ)*I)+(p:ℂ)*Complex.exp ((b:ℂ)*I)-
       (1-(p:ℂ)*(1-(p:ℂ))*(u:ℂ)^2/2)=(1-(p:ℂ))*E a+(p:ℂ)*E b := by
    dsimp only [a,b,E,T]; push_cast; ring
  change ‖(1-(p:ℂ))*Complex.exp ((a:ℂ)*I)+(p:ℂ)*Complex.exp ((b:ℂ)*I)-_‖≤_
  rw [mix]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hp,abs_of_nonneg q]
  apply (add_le_add (mul_le_mul_of_nonneg_left ar q) (mul_le_mul_of_nonneg_left br hp)).trans
  rw [an,bn]
  have diff : p^2+(1-p)^2≤1 := by nlinarith only [mul_nonneg hp q]
  calc _ = (p*(1-p)*|u|^3)*(p^2+(1-p)^2) := by ring
       _ ≤ _ := mul_le_of_le_one_right (by positivity) diff

end GTAll.ERCenter
