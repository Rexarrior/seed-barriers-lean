import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace GTAll.Concentration

/-- The scalar exponential estimate with the exact factor 1/3 used for
    bounded increments in the stopped martingale and row Bernstein bounds. -/
theorem exponential_remainder (x a : ℝ) (hx : x≤a) (ha : a<3) :
    Real.exp x≤1+x+x^2/(2*(1-a/3)) := by
  let D := fun t : ℝ => 1+2*t/3+t^2/6-(1-t/3)*Real.exp t
  let G := fun t : ℝ => (2+t)/3-(2-t)/3*Real.exp t
  have derivD (t : ℝ) : HasDerivAt D (G t) t := by
    dsimp [D,G]
    convert ((((hasDerivAt_const t 1).add (((hasDerivAt_id t).const_mul 2).div_const 3)).add
      ((hasDerivAt_pow 2 t).div_const 6)).sub (((hasDerivAt_const t 1).sub ((hasDerivAt_id t).div_const 3)).mul (Real.hasDerivAt_exp t))) using 1; simp only [id_eq]; ring
  have derivG (t : ℝ) : HasDerivAt G ((1-(1-t)*Real.exp t)/3) t := by
    dsimp [G]
    convert ((((hasDerivAt_const t 2).add (hasDerivAt_id t)).div_const 3).sub
      ((((hasDerivAt_const t 2).sub (hasDerivAt_id t)).div_const 3).mul (Real.hasDerivAt_exp t))) using 1; simp only [id_eq]; ring
  have non (t : ℝ) : 0≤(1-(1-t)*Real.exp t)/3 := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-t)) (Real.exp_pos t).le
    rw [←Real.exp_add,neg_add_cancel,Real.exp_zero] at h; linarith
  have mono : Monotone G := monotone_of_deriv_nonneg (fun t => (derivG t).differentiableAt)
    (fun t => (derivG t).deriv ▸ non t)
  have g0 : G 0=0 := by norm_num [G]
  have d0 : D 0=0 := by norm_num [D]
  have good : 0≤D x := by
    by_cases h : 0≤x
    · have m := monotoneOn_of_deriv_nonneg (convex_Ici (0:ℝ)) (fun t _ => (derivD t).continuousAt.continuousWithinAt)
        (fun t _ => (derivD t).differentiableAt.differentiableWithinAt)
        (fun t ht => by rw [(derivD t).deriv,←g0]; exact mono (interior_subset ht))
      exact d0 ▸ m (Set.mem_Ici.mpr le_rfl) h h
    · have m := antitoneOn_of_deriv_nonpos (convex_Iic (0:ℝ)) (fun t _ => (derivD t).continuousAt.continuousWithinAt)
        (fun t _ => (derivD t).differentiableAt.differentiableWithinAt)
        (fun t ht => by rw [(derivD t).deriv,←g0]; exact mono (show t≤0 from Set.mem_Iic.mp (interior_subset (s:=Set.Iic (0:ℝ)) ht)))
      exact d0 ▸ m (le_of_not_ge h) (Set.mem_Iic.mpr le_rfl) (le_of_not_ge h)
  have denominator : 0<2*(1-x/3) := by linarith
  have first : Real.exp x≤1+x+x^2/(2*(1-x/3)) := by
    apply sub_le_iff_le_add'.mp
    apply (le_div_iff₀ denominator).mpr
    dsimp [D] at good; nlinarith
  apply first.trans
  apply add_le_add_left
  exact div_le_div_of_nonneg_left (sq_nonneg x) (by linarith) (by linarith)

end GTAll.Concentration
