import GTAll.ClockVarianceScales

namespace GTAll.ClockMargins
open Finset Set Filter GTAll.Clocks
set_option autoImplicit false

/-- A single exponent controls every term of the actual stopped-queue
    inequality once its three denominators are bounded. -/
theorem queue_exponents {e a D V r M N n d K : ℝ} (ep : 0<e) (dp : 0<d) (kp : 0<K)
    (N0 : 0≤N) (flag : Prop) [Decidable flag]
    (wp : 0<2*(4*Real.exp (4*r)*M*r+2*Real.exp (2*r)*e/3)) (vp : 0<2*(V+D*e/3))
    (ap : 0<2*a*D^2)
    (w : 2*(4*Real.exp (4*r)*M*r+2*Real.exp (2*r)*e/3)≤K*(e^2*d^5/n))
    (v : 2*(V+D*e/3)≤K*(e^2*d^5/n)) (seed : 2*a*D^2≤K*(e^2*d^5/n)) :
    2*Real.exp (-(e^2)/(2*(4*Real.exp (4*r)*M*r+2*Real.exp (2*r)*e/3)))+
      2*N*(Real.exp (-(e^2)/(2*(V+D*e/3)))+(if flag then 0 else Real.exp (-(e^2)/(2*a*D^2))))≤
      (2+4*N)*Real.exp (-(1/K)*(n/d^5)) := by
  let R := Real.exp (-(1/K)*(n/d^5))
  have bound {B : ℝ} (positive : 0<B) (lim : B≤K*(e^2*d^5/n)) :
      Real.exp (-(e^2)/B)≤R := by
    apply Real.exp_le_exp.mpr
    have q := div_le_div_of_nonneg_left (sq_nonneg e) positive lim
    have id : e^2/(K*(e^2*d^5/n))=(1/K)*(n/d^5) := by field_simp; ring
    rw [id] at q
    rw [neg_div]; linarith
  have s : (if flag then 0 else Real.exp (-(e^2)/(2*a*D^2)))≤R := by split_ifs; exact (Real.exp_pos _).le; exact bound ap seed
  have u := mul_le_mul_of_nonneg_left (bound wp w) (by norm_num : (0:ℝ)≤2)
  have t := mul_le_mul_of_nonneg_left (add_le_add (bound vp v) s) (by positivity : 0≤2*N)
  apply (add_le_add u t).trans_eq; dsimp [R]; ring

/-- Middle-interval variance and jump contributions on the scale of e^2 d^5/n;
    constants do not depend on the tile index or the horizon. -/
theorem middle_denominator {n d s L ρ : ℝ} (np : 0<n) (d1 : 1≤d) (lp : 0<L) (rp : 0<ρ)
    (lower : L/d^3≤s) :
    let e := ρ*n*d^3*s^2
    let unit := e^2*d^5/n
    n*d^2*s≤unit/(ρ^2*L^3) ∧ n*d^4*s^2≤unit/(ρ^2*L^2) ∧ n/d^2≤unit/(ρ^2*L^4) := by
  have dp : 0<d := by linarith
  have sp := (div_pos lp (pow_pos dp 3)).trans_le lower
  have p := (div_le_iff₀ (pow_pos dp 3)).mp lower
  have cube := pow_le_pow_left₀ lp.le p 3
  have sq := pow_le_pow_left₀ lp.le p 2
  have fourth := pow_le_pow_left₀ lp.le p 4
  have norm : (ρ*n*d^3*s^2)^2*d^5/n=ρ^2*n*d^11*s^4 := by field_simp; ring
  dsimp only; rw [norm]
  constructor
  · apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left cube (by positivity : 0≤ρ^2*n*d^2*s)]
  constructor
  · apply (le_div_iff₀ (by positivity)).mpr
    have a := mul_le_mul_of_nonneg_left sq (by positivity : 0≤ρ^2*n*d^4*s^2)
    have b := mul_le_mul_of_nonneg_left d1 (by positivity : 0≤ρ^2*n*d^10*s^4)
    nlinarith only [a,b]
  · apply (le_div_iff₀ (by positivity)).mpr
    apply le_of_mul_le_mul_right (a:=d^2) _ (sq_pos_of_pos dp)
    have a := mul_le_mul_of_nonneg_left fourth (by positivity : 0≤ρ^2*n)
    have b := mul_le_mul_of_nonneg_left d1 (by positivity : 0≤ρ^2*n*d^12*s^4)
    rw [show n/d^2*(ρ^2*L^4)*d^2=n*(ρ^2*L^4) by field_simp]
    nlinarith only [a,b]

theorem early_grid {K ρ L n d r : ℝ} (rp : 0<ρ) (np : 0<n) (dp : 0<d)
    (r0 : 0≤r) (endpt : r≤K*L/d^3) :
    ((⌈4*r*(n*(2*d)^2)/(ρ*n/d^3)⌉₊+1:ℕ):ℝ)≤2+(16*K*L/ρ)*d^2 := by
  have h := Nat.ceil_lt_add_one (show 0≤4*r*(n*(2*d)^2)/(ρ*n/d^3) by positivity)
  have a := mul_le_mul_of_nonneg_right endpt (by positivity : 0≤4*n*(2*d)^2/(ρ*n/d^3))
  have b : 4*r*(n*(2*d)^2)/(ρ*n/d^3)≤(16*K*L/ρ)*d^2 := by convert a using 1 <;> field_simp <;> ring
  push_cast; linarith

end GTAll.ClockMargins
