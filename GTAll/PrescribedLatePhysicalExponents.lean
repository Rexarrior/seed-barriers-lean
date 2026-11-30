import GTAll.PrescribedLateCommonExponent

namespace GTAll.ClockMargins
open Real GTAll.Clocks

/-- Price the three physical Bernstein denominators with the same tolerance
on one late dyadic interval. In particular its right endpoint may be
truncated, and the linear term in the vertex denominator is retained. -/
theorem late_physical_exponents {n d K h r M a ρ C : ℝ} (np : 0<n) (dp : 0<d)
    (kp : 0<K) (hp : 0<h) (rn : 0≤r) (right : r≤2*h) (mn : 0≤M) (ends : M≤2*n*d)
    (ap : 0<a) (rp : 0<ρ) (small : ρ≤1) (Cpos : 1≤C) (degree : K≤C*d^2) :
    let z := hitProb r
    let e := ρ*n*d*K*h^2
    let V := min (n*(2*d)^2) (n*(10*d^2*z+8*d^4*z^2))
    let L := exp (4*r)
    (ρ^2/(100+4*C))*(n*K^2*h^3/(1+d^2*h)) ≤ e^2/(2*(V+2*d*e/3)) ∧
    (ρ^2/8)*(n^2*K^2*h^4/a) = e^2/(2*a*(2*d)^2) ∧
    (ρ^2/(36*L))*(n*d*K^2*h^3/(1+K*h)) ≤ e^2/(2*(4*L*M*r+2*exp (2*r)*e/3)) := by
  intro z e V L
  have Cp := zero_lt_one.trans_le Cpos
  have zp : 0≤z := (clock_time_hit rn).1.1
  have zle : z≤2*h := by
    apply le_trans _ right
    dsimp only [z,hitProb]
    linarith only [add_one_le_exp (-r)]
  have epos : 0<e := by dsimp only [e]; positivity
  have es : e≤n*d*K*h^2 := by
    dsimp only [e]
    nlinarith only [mul_le_mul_of_nonneg_right small (show 0≤n*d*K*h^2 by positivity)]
  have single : 10*d^2*z+8*d^4*z^2≤20*d^2*h+32*d^4*h^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left zle (show 0≤10*d^2 by positivity),
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zp zle 2) (show 0≤8*d^4 by positivity)]
  have vn : 0≤V := by dsimp only [V]; positivity
  have v : V≤n*(20*d^2*h+32*d^4*h^2) :=
    (min_le_right _ _).trans (mul_le_mul_of_nonneg_left single np.le)
  have lin : 2*d*e≤2*C*n*d^4*h^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left es (show 0≤2*d by positivity),
      mul_le_mul_of_nonneg_right degree (show 0≤2*n*d^2*h^2 by positivity)]
  have den : 2*(V+2*d*e/3)≤(100+4*C)*n*d^2*h*(1+d^2*h) := by
    nlinarith only [v,lin,mul_nonneg (show 0≤4*C by positivity) (show 0≤n*d^2*h by positivity),
      mul_nonneg Cp.le (show 0≤n*d^4*h^2 by positivity),
      show 0≤n*d^2*h by positivity,show 0≤n*d^4*h^2 by positivity]
  have lp : 0<L := exp_pos _
  have esc : exp (2*r)≤L := exp_le_exp.mpr (by linarith only [rn])
  have mr : M*r≤(2*n*d)*(2*h) := mul_le_mul ends right rn (by positivity)
  have free : 2*(4*L*M*r+2*exp (2*r)*e/3)≤36*L*n*d*h*(1+K*h) := by
    nlinarith only [mul_le_mul_of_nonneg_left mr lp.le,
      mul_le_mul_of_nonneg_right esc epos.le,mul_le_mul_of_nonneg_left es lp.le,
      show 0≤L*n*d*h by positivity,show 0≤L*n*d*K*h^2 by positivity]
  constructor
  · calc _ = e^2/((100+4*C)*n*d^2*h*(1+d^2*h)) := by
           dsimp only [e]; field_simp; ring
         _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) den
  constructor
  · dsimp only [e]; field_simp; ring
  · calc _ = e^2/(36*L*n*d*h*(1+K*h)) := by
           dsimp only [e]; field_simp; ring
         _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) free

end GTAll.ClockMargins
