import GTAll.LateMargins
import GTAll.DeadlineStationaryCurve

namespace GTAll.ERCenter

/-- The middle interval's Bernstein exponent remains of order n/d⁵ all
the way down to the first included integer rank. The algebra uses the
quadratic drift and the sharper variance envelope z+d²z²/2. -/
theorem middle_bernstein_exponent {n d z a V : ℝ} (np : 0<n) (d1 : 1≤d) (zp : 0<z) (ap : 0<a)
    (left : 1≤d^3*z) (vn : 0≤V) (budget : V≤n*(z+d^2*z^2/2)) :
    let e := a*n*d^2*z^2
    (a^2/(4+2*a/3))*n/d^5 ≤ e^2/(2*(V+e/3)) := by
  let e := a*n*d^2*z^2
  let y := d^9*z^4
  have dp := zero_lt_one.trans_le d1
  have ep : 0<e := by dsimp only [e]; positivity
  have y0 : 0≤y := by dsimp only [y]; positivity
  have one (j : ℕ) : 1≤(d^3*z)^j := one_le_pow₀ left
  have lz : z≤y := (le_mul_of_one_le_right zp.le (one 3)).trans_eq (by dsimp only [y]; ring)
  have half : d^2*z^2≤y := by
    have p := le_mul_of_one_le_right (show 0≤d^2*z^2 by positivity) (one 2)
    have b : d^8*z^4≤d^9*z^4 := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ d1 (by decide : 8≤9)) (by positivity)
    exact p.trans (le_of_eq_of_le (by ring) b)
  have gb : 2*(V+e/3)≤n*(4+2*a/3)*y := by
    have m := mul_le_mul_of_nonneg_left lz np.le
    have b := mul_le_mul_of_nonneg_left half np.le
    have h := mul_le_mul_of_nonneg_left half (mul_nonneg ap.le np.le)
    dsimp only [e]
    linarith only [budget,m,b,h,mul_nonneg np.le y0]
  change _≤e^2/(2*(V+e/3))
  apply (le_div_iff₀ (by positivity : 0<2*(V+e/3))).mpr
  apply (mul_le_mul_of_nonneg_left gb (by positivity : 0≤a^2/(4+2*a/3)*n/d^5)).trans_eq
  dsimp only [e,y]
  field_simp
  ring

/-- On the final interval a fixed positive drift fraction gives an
exponent linear in the population, uniformly in the seed budget. -/
theorem final_bernstein_exponent {n d f V : ℝ} (np : 0<n) (d1 : 1≤d) (fp : 0<f)
    (vn : 0≤V) (budget : V≤n) :
    (f^2/(2*(1+f/3)))*n/d^5≤(f*n)^2/(2*(V+f*n/3)) := by
  have dp := zero_lt_one.trans_le d1
  have val : 0≤f^2/(2*(1+f/3))*n := by positivity
  have bound : f^2/(2*(1+f/3))*n/d^5≤f^2/(2*(1+f/3))*n := by
    simpa only [div_one] using div_le_div_of_nonneg_left val zero_lt_one (one_le_pow₀ (n:=5) d1)
  apply bound.trans
  apply (le_div_iff₀ (by positivity : 0<2*(V+f*n/3))).mpr
  have up := mul_le_mul_of_nonneg_left (add_le_add_right budget (f*n/3)) (by norm_num : (0:ℝ)≤2)
  apply (mul_le_mul_of_nonneg_left up val).trans_eq
  field_simp
  ring

end GTAll.ERCenter
