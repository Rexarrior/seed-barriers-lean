import GTAll.PrescribedRegularResidualExponent
import GTAll.PrescribedRegularResidualSize
namespace GTAll.Prescribed
open Real

/-- In the small-set regime, paying the vertex entropy at the smallest
admissible size bounds every larger admissible residual at the same time. -/
theorem small_set_entropy_increases {n a x : ℝ} (np : 0<n) (ap : 0<a) (ax : a≤x)
    (sufficient : 1≤log (n/x)) :
    a*log (n/a)≤x*log (n/x) := by
  have xp := ap.trans_le ax
  have factor : n/a=n/x*(x/a) := by field_simp
  rw [factor,log_mul (div_pos np xp).ne' (div_pos xp ap).ne',mul_add]
  have inc := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos xp ap)) ap.le
  have pay := mul_le_mul_of_nonneg_left sufficient (sub_nonneg.mpr ax)
  have eq : a*(x/a-1)=x-a := by field_simp
  rw [eq] at inc
  linarith only [inc,pay]

/-- The simplicity-conditioning exponent is absorbed uniformly in
every admissible residual size as soon as log n and d are large.
The price n^{-3} can then be summed over all nonempty integer sizes. -/
theorem large_regular_entropy_dominates {n d m ε : ℝ} (np : 1<n) (dp : 0<d) (ep : 0<ε) (eu : ε≤1)
    (sparse : d≤sqrt n) (enough : ε*d≤m) (small : 1≤log (n/m))
    (wide : 96*16≤ε^2*log n) (grows : 64≤ε^2*d^2) :
    exp (24*d^2-(ε/8)*d*m*log (n/m))≤exp (-3*log n) := by
  have npos := zero_lt_one.trans np
  have ln := log_pos np
  have ap := mul_pos ep dp
  have shrink : ε*d≤sqrt n := (mul_le_of_le_one_left dp.le eu).trans sparse
  have root := sqrt_pos.mpr npos
  have sq := sq_sqrt npos.le
  have divbd : sqrt n≤n/(ε*d) := (le_div_iff₀ ap).mpr
    ((mul_le_mul_of_nonneg_left shrink root.le).trans_eq (by rw [←pow_two,sq]))
  have lr := log_le_log root divbd
  have logSq : 2*log (sqrt n)=log n := by rw [←show ((2:ℕ):ℝ)=2 by norm_num,←log_pow,sq]
  have entropy := small_set_entropy_increases npos ap enough small
  have minprice := mul_le_mul_of_nonneg_left (show log n/2≤log (n/(ε*d)) by linarith only [lr,logSq]) ap.le
  have p := mul_le_mul_of_nonneg_left (minprice.trans entropy) (by positivity : 0≤ε*d/8)
  have absorb := mul_le_mul_of_nonneg_right wide (sq_nonneg d)
  have decay := mul_le_mul_of_nonneg_right grows ln.le
  apply exp_le_exp.mpr
  nlinarith only [p,absorb,decay]
end GTAll.Prescribed
