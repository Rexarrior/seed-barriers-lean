import GTAll.ReferenceMargins

namespace GTAll.ERFixedMargin
open GTAll.ERCenter GTAll.Rows GTAll.Prescribed

set_option autoImplicit false

/-- The exact finite binomial response on the middle interval. The constants
    control the cubic Taylor error and the finite-trial Poisson error separately. -/
theorem middle_drift {c q d n : ℝ} {g : ℕ → ℝ} (law : ThresholdLaw c q d g)
    (hd : 0<d) (hn : 0<n) (rate : d/n≤1) (curv : q/2≤s g)
    (t : ℕ) (trials : 16≤q*t) (left : 16*c≤q*d^3*((t:ℝ)/n)) (right : d*((t:ℝ)/n)≤q/64) :
    (q/16)*(d*((t:ℝ)/n))^2≤bin (d/n) t g-((t:ℝ)/n) := by
  let y := (t:ℝ)/n
  let x := d*y
  have yp : 0≤y := div_nonneg (Nat.cast_nonneg _) hn.le
  have xp : 0≤x := mul_nonneg hd.le yp
  have prob : (t:ℝ)*(d/n)=x := by dsimp [x,y]; ring
  have hg (j : ℕ) : |g j|≤1 := by rw [abs_of_nonneg (law.support j).1]; exact (law.support j).2
  have tay := response_taylor hg 2 xp
  have poly : |response g x-(g 1*x+s g*x^2/2)|≤4*x^3 := by
    convert tay using 1 <;> norm_num [Finset.sum_range_succ,Nat.factorial,Function.iterate_succ_apply',s,delta,law.zero] <;> ring
  have compare := binomial_poisson (div_nonneg hd.le hn.le) rate t g law.support
  rw [prob] at compare
  have fin : (t:ℝ)*(d/n)^2≤(q/16)*x^2 := by
    rw [←prob]
    nlinarith only [mul_le_mul_of_nonneg_right trials (mul_nonneg (Nat.cast_nonneg (α:=ℝ) t) (sq_nonneg (d/n)))]
  have cube : 4*x^3≤q/16*x^2 := by
    change x≤q/64 at right
    nlinarith only [mul_le_mul_of_nonneg_right right (sq_nonneg x)]
  have lin : c/d*y≤q/16*x^2 := by
    apply le_of_mul_le_mul_left (a:=d) _ hd
    have a := mul_le_mul_of_nonneg_right left yp
    dsimp only [x]; change 16*c*y≤q*d^3*y*y at a
    field_simp; nlinarith only [a]
  have g1 : g 1*x=y-c/d*y := by rw [law.first]; dsimp only [x]; field_simp; ring
  change q/16*x^2≤bin (d/n) t g-y
  nlinarith only [(abs_le.mp poly).1,(abs_le.mp compare).1,fin,cube,lin,g1,
    mul_le_mul_of_nonneg_right curv (sq_nonneg x)]

/-- Lower bound from splitting trials into two independent blocks. -/
theorem late_two_hit {c q d : ℝ} {g : ℕ → ℝ} (law : ThresholdLaw c q d g)
    (mono : Monotone g) (hq : 0≤q) {p : ℝ} (hp : 0≤p) (hp' : p≤1) (t : ℕ) (two : 2≤t)
    {x : ℝ} (x0 : 0≤x) (mean : x≤(t:ℝ)*p) :
    q*(x/(3+x))^2≤bin p t g := by
  let a := t/2
  have cut : 2*a≤t := by dsimp [a]; omega
  have enough : (t:ℝ)≤3*a := by exact_mod_cast (show t≤3*a by dsimp [a]; omega)
  have al : 0≤(a:ℝ)*p := mul_nonneg (Nat.cast_nonneg _) hp
  have b := mean.trans (mul_le_mul_of_nonneg_right enough hp)
  have rat : x/(3+x)≤a*p/(1+a*p) := by
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr; nlinarith only [b]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg x0 (by linarith)) rat 2) hq).trans
  exact two_hit_lower hp hp' hq cut (fun j => (law.support j).1) (fun j hj =>
    (show q≤g 2 by linarith only [law.second,(law.support 1).1]).trans (mono hj))

/-- A fixed large mean giving a uniform lower bound past any beta below q. -/
theorem choose_late_mean {q β : ℝ} (b : β<q) (q0 : 0<q) :
    ∃ K : ℝ,0<K ∧ (q+β)/2≤q*(K/(3+K))^2 := by
  let K := 1+12*q/(q-β)
  have gap : 0<q-β := sub_pos.mpr b
  have Kp : 0<K := by dsimp [K]; positivity
  have le : 12*q≤(q-β)*(3+K) := by dsimp [K]; field_simp; nlinarith
  have den : 0<3+K := by linarith
  have h : 6*q/(3+K)≤(q-β)/2 := (div_le_iff₀ den).mpr (by linear_combination le/2)
  have exactRat : K/(3+K)=1-3/(3+K) := by field_simp
  refine ⟨K,Kp,?_⟩; rw [exactRat]
  nlinarith only [h,mul_nonneg q0.le (sq_nonneg (3/(3+K))),show 6*q/(3+K)=2*q*(3/(3+K)) by ring]

end GTAll.ERFixedMargin
