import GTAll.ClockExponentCost
import GTAll.ClockVarianceScales

namespace GTAll.CubicPassage
open GTAll.ClockMargins GTAll.Clocks
set_option autoImplicit false

/-- On a cubic clock tile write x=d²u. The same calculation covers x=1
    for the early tile. The terms below are the actual vertex variance,
    Bernstein jump, seed variance, service exposure and grid size. -/
theorem cubic_clock_table {n d x ρ K U B z l r : ℝ} (np : 0<n) (d1 : 1≤d) (x1 : 1≤x)
    (rp : 0<ρ) (kp : 0<K) (up : 0≤U) (bp : 0≤B) (zp : 0≤z)
    (zr : z≤K*x/d^2) (ru : r≤U*z) (lp : 0≤l) (lr : l≤r) (a : ℕ) (seeds : (a:ℝ)≤B*n/d^3) :
    let e := ρ*n*x^3/d^2
    let unit := e^2*d^4/n
    n*d^2*z≤K/ρ^2*unit ∧ n*d^4*z^2≤K^2/ρ^2*unit ∧
    2*d*e≤2/ρ*unit ∧ 2*a*(2*d)^2≤8*B/ρ^2*unit ∧ n*d*r≤U*K/ρ^2*unit ∧
    ((⌈4*(r-l)*(n*(2*d)^2)/e⌉₊+1:ℕ):ℝ)≤2+16*U*K/ρ*d^2 := by
  have dp : 0<d := by linarith
  have xp : 0<x := by linarith
  have x6 := pow_le_pow_right₀ x1 (show 1≤6 by decide)
  have x2 := pow_le_pow_right₀ x1 (show 2≤6 by decide)
  have x3 := pow_le_pow_right₀ x1 (show 3≤6 by decide)
  have x0 := one_le_pow₀ (n:=6) x1
  have norm : (ρ*n*x^3/d^2)^2*d^4/n=ρ^2*n*x^6 := by field_simp; ring
  let e := ρ*n*x^3/d^2
  have ef : 0<e := by dsimp [e]; positivity
  have zx := (le_div_iff₀ (pow_pos dp 2)).mp zr
  have zq := pow_le_pow_left₀ (mul_nonneg zp (sq_nonneg d)) zx 2
  have rt := ru.trans (mul_le_mul_of_nonneg_left zr up)
  have rt' : r*d^2≤U*K*x := (le_div_iff₀ (pow_pos dp 2)).mp (by convert rt using 1; ring)
  have ri : r*d≤r*d^2 := by
    have rp' := lp.trans lr
    nlinarith only [mul_nonneg (mul_nonneg rp' dp.le) (sub_nonneg.mpr d1)]
  have grid : 4*(r-l)*(n*(2*d)^2)/e≤16*U*K/ρ*d^2 := by
    have xr : x≤x^3 := by simpa using pow_le_pow_right₀ x1 (show 1≤3 by decide)
    apply (div_le_iff₀ ef).mpr
    rw [show 16*U*K/ρ*d^2*e=16*U*K*n*x^3 by dsimp [e]; field_simp; ring]
    nlinarith only [mul_le_mul_of_nonneg_left rt' (show 0≤16*n by positivity),
      mul_nonneg lp (show 0≤16*n*d^2 by positivity),mul_le_mul_of_nonneg_left xr (show 0≤16*U*K*n by positivity)]
  have rlp := sub_nonneg.mpr lr
  have ceil := Nat.ceil_lt_add_one (show 0≤4*(r-l)*(n*(2*d)^2)/e by positivity)
  dsimp only; rw [norm]
  have cancel (y : ℝ) : y/ρ^2*(ρ^2*n*x^6)=y*n*x^6 := by field_simp; ring
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [cancel]; nlinarith only [mul_le_mul_of_nonneg_left zx np.le,mul_le_mul_of_nonneg_left x6 (show 0≤K*n by positivity)]
  · rw [cancel]; nlinarith only [mul_le_mul_of_nonneg_left zq np.le,mul_le_mul_of_nonneg_left x2 (show 0≤K^2*n by positivity)]
  · rw [show 2*d*(ρ*n*x^3/d^2)=2*ρ*n*x^3/d by field_simp; ring,
      show 2/ρ*(ρ^2*n*x^6)=2*ρ*n*x^6 by field_simp; ring,div_le_iff₀ dp]
    nlinarith only [mul_le_mul_of_nonneg_left x3 (show 0≤2*ρ*n by positivity),mul_nonneg (show 0≤2*ρ*n*x^6 by positivity) (sub_nonneg.mpr d1)]
  · have aa := (le_div_iff₀ (pow_pos dp 3)).mp seeds
    rw [cancel]; nlinarith only [mul_le_mul_of_nonneg_left x0 (show 0≤8*B*n by positivity),aa,
      mul_nonneg (show 0≤(a:ℝ)*d^2 by positivity) (sub_nonneg.mpr d1)]
  · rw [cancel]; nlinarith only [mul_le_mul_of_nonneg_left (ri.trans rt') np.le,mul_le_mul_of_nonneg_left x6 (show 0≤U*K*n by positivity)]
  · push_cast; change (⌈4*(r-l)*(n*(2*d)^2)/e⌉₊:ℝ)+1≤_
    linarith
end GTAll.CubicPassage
