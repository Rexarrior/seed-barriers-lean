import GTAll.ERIntensity
import Mathlib.Algebra.Order.Round
namespace GTAll.ERFixedMargin
open GTAll.ERCenter GTAll.Rows Set Real

/-- The deterministic queue in the subcritical ER test changes by a uniformly
bounded amount when the actual early test coordinate is rounded to the nearest
integer, including ties. The constant is independent of n,d,g and the seed fraction. -/
theorem er_nearest_early_test {c q d n L α z : ℝ} {g : ℕ → ℝ} (law : ThresholdLaw c q d g)
    (cn : 0≤c) (d1 : 1≤d) (pop : d^3≤n) (Ln : 0≤L) (seed : α∈Icc 0 1)
    (early : z∈Icc 0 (L/d^3)) :
    let H := fun y => α+(1-α)*response g (d*y)-y
    let T := round (n*z)
    0≤T ∧ |n*H ((T:ℝ)/n)-n*H z|≤(2+4*(L+1))/2 := by
  intro H T
  have dp : 0<d := zero_lt_one.trans_le d1
  have np : 0<n := (pow_pos dp 3).trans_le pop
  let y := (T:ℝ)/n
  let K := 2+4*(L+1)
  have er : |n*z-(T:ℝ)|≤1/2 := abs_sub_round _
  have tn : 0≤T := by
    by_contra! neg
    have b : (T:ℝ)≤ -1 := by exact_mod_cast (show T≤ -1 by omega)
    linarith only [(abs_le.mp er).2,mul_nonneg np.le early.1,b]
  refine ⟨tn,?_⟩
  have capz : d^2*z≤L := by
    have h := (le_div_iff₀ (pow_pos dp 3)).mp early.2
    have step : d^2≤d^3 := by rw [pow_succ d 2];exact le_mul_of_one_le_right (sq_nonneg d) d1
    linarith only [mul_le_mul_of_nonneg_right step early.1,h]
  have dn : d^2≤n := by
    apply le_trans _ pop;rw [pow_succ d 2];exact le_mul_of_one_le_right (sq_nonneg d) d1
  have jump : |y-z|≤(1/2)/n := by
    change |(T:ℝ)/n-z|≤_
    rw [show (T:ℝ)/n-z=((T:ℝ)-n*z)/n by field_simp,abs_div,abs_of_pos np,abs_sub_comm]
    exact div_le_div_of_nonneg_right er np.le
  have capy : d^2*y≤L+1 := by
    have h := mul_le_mul_of_nonneg_left (abs_le.mp jump).2 (sq_nonneg d)
    have small : d^2*((1/2)/n)≤1 := by
      rw [←mul_div_assoc];apply (div_le_iff₀ np).mpr;linarith only [dn,sq_nonneg d]
    linarith only [h,small,capz]
  have hg (i : ℕ) : |g i|≤1 := by rw [abs_of_nonneg (law.support i).1];exact (law.support i).2
  have hd (i : ℕ) : |delta g i|≤2 := by simpa using GTAll.Prescribed.abs_delta hg 1 i
  have slope (v : ℝ) (vn : 0≤v) (vc : d^2*v≤L+1) : |d*response (delta g) (d*v)|≤1+4*(L+1) := by
    have h := response_taylor hd 0 (mul_nonneg dp.le vn)
    have h' : |response (delta g) (d*v)-g 1|≤4*(d*v) := by norm_num [Finset.sum_range_succ,delta,law.zero] at h;exact h
    have base : d*g 1≤1 := by rw [law.first,mul_div_cancel₀ _ dp.ne'];linarith only [div_nonneg cn dp.le]
    have absSum := abs_add_le (response (delta g) (d*v)-g 1) (g 1)
    rw [sub_add_cancel,abs_of_nonneg (law.support 1).1] at absSum
    rw [abs_mul,abs_of_pos dp]
    have mul := mul_le_mul_of_nonneg_left (absSum.trans (add_le_add_right h' _)) dp.le
    linarith only [mul,base,vc]
  let deriv := fun v => (1-α)*(d*response (delta g) (d*v))-1
  have diff v : HasDerivAt H (deriv v) v := by
    have f := (response_deriv hg (d*v)).comp v ((hasDerivAt_id v).const_mul d)
    convert (((hasDerivAt_const v α).add (f.const_mul (1-α))).sub (hasDerivAt_id v)) using 1
    dsimp [deriv];ring
  have ord (a b : ℝ) (an : 0≤a) (ab : a≤b) (bc : d^2*b≤L+1) : |H b-H a|≤K*(b-a) := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (a:=a) (b:=b) (f':=deriv)
      (fun x _ => (diff x).hasDerivWithinAt) (C:=K) (fun x hx => by
        rw [Real.norm_eq_abs];dsimp only [deriv]
        apply (abs_sub _ _).trans
        rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr seed.2),abs_one]
        have bd := slope x (an.trans hx.1) ((mul_le_mul_of_nonneg_left hx.2.le (sq_nonneg d)).trans bc)
        have m := mul_le_mul (show 1-α≤1 by linarith only [seed.1]) bd (abs_nonneg _) zero_le_one
        dsimp only [K];linarith only [m]) b ⟨ab,le_rfl⟩
    simpa only [Real.norm_eq_abs] using h
  have lip : |H y-H z|≤K*|y-z| := by
    rcases le_total z y with zy|yz
    · rw [abs_of_nonneg (sub_nonneg.mpr zy)];exact ord z y early.1 zy capy
    · rw [abs_sub_comm (H y),abs_sub_comm y,abs_of_nonneg (sub_nonneg.mpr yz)]
      exact ord y z (div_nonneg (by exact_mod_cast tn) np.le) yz (by linarith only [capz])
  change |n*H y-n*H z|≤K/2
  rw [←mul_sub,abs_mul,abs_of_pos np]
  apply (mul_le_mul_of_nonneg_left (lip.trans (mul_le_mul_of_nonneg_left jump (by dsimp [K];linarith))) np.le).trans_eq
  field_simp;ring
end GTAll.ERFixedMargin
