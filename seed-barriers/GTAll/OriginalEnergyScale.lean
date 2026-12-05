import GTAll.DeadlineStationaryCurve
import GTAll.DeadlineUniformGrowth
namespace GTAll.Service
open GTAll.Quenched Filter Topology Real
set_option maxHeartbeats 500000

/-- Stationarity is applied at k, whereas the field uses the actual tested
budget a. This bound retains the entire budget displacement. -/
theorem shifted_phase_coefficient {n d s S₂ M₂ t k a F lo C J : ℝ}
    (np : 0<n) (d1 : 1≤d) (lp : 0<lo) (cn : 0≤C) (jn : 0≤J)
    (count : 0≤M₂) (pop : M₂≤n) (sus : 0≤S₂) (size : S₂/n≤C)
    (gap : |a-k|≤J*n/d^4) (der : lo*d≤s-t*F)
    (stat : M₂*(d/n)^2*retainedMass s (S₂/n*k) t F*(s-t*F)=1) :
    |M₂*(d/n)^2*retainedMass s (S₂/n*a) t F|≤(1/lo+C*J)/d := by
  have dp := zero_lt_one.trans_le d1
  have pp := (mul_pos lp dp).trans_le der
  have eq : M₂*(d/n)^2*retainedMass s (S₂/n*k) t F=1/(s-t*F) :=
    (eq_div_iff pp.ne').mpr stat
  have id : M₂*(d/n)^2*retainedMass s (S₂/n*a) t F =
    M₂*(d/n)^2*retainedMass s (S₂/n*k) t F+M₂*(d/n)^2*(S₂/n)*(a-k) := by
    dsimp only [retainedMass]; ring
  have price := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right pop (sq_nonneg (d/n))) size
    (div_nonneg sus np.le) (mul_nonneg np.le (sq_nonneg _))) gap (abs_nonneg _) (by positivity)
  rw [id,eq]
  apply (abs_add_le ..).trans
  rw [abs_of_pos (one_div_pos.mpr pp),abs_mul,
    abs_of_nonneg (mul_nonneg (mul_nonneg count (sq_nonneg _)) (div_nonneg sus np.le))]
  apply (add_le_add (one_div_le_one_div_of_le (mul_pos lp dp) der) price).trans
  have simplify : n*(d/n)^2*C*(J*n/d^4)=C*J/d^2 := by field_simp [np.ne',dp.ne']; ring
  rw [simplify]
  have pow : d≤d^2 := by nlinarith only [mul_nonneg dp.le (sub_nonneg.mpr d1)]
  exact (add_le_add_left (div_le_div_of_nonneg_left (mul_nonneg cn jn) dp pow) _).trans_eq (by ring)

/-- Cancellation of the original finite-energy prefactor including the ceiling
in K and the paper's q-dependent width. Uniform for the indicated q and all
component populations on the cubic band. -/
theorem original_energy_scale_price {n d q K₀ α C T S₃ : ℝ}
    (np : 0<n) (dp : 0<d) (qp : 0<q) (kp : 0<K₀) (tn : 0≤T)
    (large : 1≤K₀*n/(q*d^4)) (size : |α|≤C/d) (mass : S₃≤T*n*d^2) :
    let p := d/n
    let K := ⌈K₀*n/(q*d^4)⌉₊
    let w := sqrt (n/(q*d^3))
    α^2*p*S₃*K/w^2≤2*C^2*T*K₀ := by
  intro p K w
  have z : 0≤K₀*n/(q*d^4) := by positivity
  have kc : (K:ℝ)≤2*(K₀*n/(q*d^4)) := by
    have up := (Nat.ceil_lt_add_one z).le
    dsimp only [K]; linarith only [up,large]
  have ww : w^2=n/(q*d^3) := Real.sq_sqrt (by positivity)
  have sq := pow_le_pow_left₀ (abs_nonneg _) size 2
  rw [sq_abs] at sq
  rw [ww]
  have a := mul_le_mul_of_nonneg_right sq (div_nonneg dp.le np.le)
  have b := (mul_le_mul_of_nonneg_left mass (mul_nonneg (sq_nonneg α) (div_nonneg dp.le np.le))).trans
    (mul_le_mul_of_nonneg_right a (by positivity : 0≤T*n*d^2))
  have c := mul_le_mul b kc (Nat.cast_nonneg _) (by positivity)
  apply (div_le_div_of_nonneg_right c (by positivity)).trans_eq
  dsimp only [p]; field_simp [np.ne',dp.ne',qp.ne']; ring
end GTAll.Service
