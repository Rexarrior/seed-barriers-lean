import GTAll.PrescribedWindowDyadicUnion

namespace GTAll.ClockMargins
open Real

/-- Substitution of the original Gaussian starting rank into the four
summed physical-stop prices. All constants here are independent of the
rate at which the Gaussian scale diverges. -/
theorem gaussian_bridge_price_at_start {n d K b h a r C : ℝ} (np : 0<n) (dp : 0<d)
    (Kp : 0<K) (bp : 0<b) (rn : 0≤r) (an : 0≤a)
    (time : b/K≤h) (seeds : a≤C*n*b^2/K) :
    let Λ := n*b^3/K
    (1+d⁻¹)/(n*K^2*h^3)+d^2/(n*K^2*h^2)+r*a/(n^2*K^2*h^4)+1/(n^2*d^2*K^2*h^4)≤
      ((1+d⁻¹)+(d^2/K)*b+C*r*b)/Λ+b^2/(d^2*Λ^2) := by
  intro Λ
  let s := b/K
  have sp : 0<s := div_pos bp Kp
  have pow (i : ℕ) : s^i≤h^i := pow_le_pow_left₀ sp.le time i
  have mono (z D : ℝ) (i : ℕ) (zn : 0≤z) (Dp : 0<D) : z/(D*h^i)≤z/(D*s^i) :=
    div_le_div_of_nonneg_left zn (mul_pos Dp (pow_pos sp i)) (mul_le_mul_of_nonneg_left (pow i) Dp.le)
  have one := mono (1+d⁻¹) (n*K^2) 3 (by positivity) (by positivity)
  have two := mono (d^2) (n*K^2) 2 (sq_nonneg _) (by positivity)
  have three := (mono (r*a) (n^2*K^2) 4 (mul_nonneg rn an) (by positivity)).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left seeds rn) (by positivity))
  have four := mono 1 (n^2*d^2*K^2) 4 zero_le_one (by positivity)
  apply (add_le_add (add_le_add (add_le_add one two) three) four).trans_eq
  dsimp only [s,Λ]; field_simp [np.ne',dp.ne',bp.ne',Kp.ne']; ring

end GTAll.ClockMargins
