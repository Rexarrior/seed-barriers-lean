import GTAll.QueueEligibleRowCost

namespace GTAll.Quenched
open Real

/-- The frozen expectation after charging row, column and replacement
errors at their manuscript orders. Only the individual seed-profile maximum
still requires its own integral over seeds and the environment. -/
theorem deterministic_early_prices {n d A B D E f k S₃ T N L e : ℝ} (R : ℕ)
    (np : 0<n) (d1 : 1≤d) (an : 0≤A) (bn : 0≤B)
    (fn : 0≤f) (kn : 0≤k) (s3 : 0≤S₃) (non : 0≤N) (ln : 0≤L) (en : 0≤e) (ep : 0≤E)
    (rank : (R:ℝ)≤A*n/d^3) (cap : E≤D*n/d^3) (rows : f≤B*n/d^4) (budget : k≤B*n/d^4)
    (power : S₃≤B*n*d^2) (nt : N≤T) (tn : T≤n) (higher : L≤n) (miss : T-N≤k) :
    let p := d/n
    sqrt (16*(N*(R.choose 2:ℝ)*p^2))+L*(R.choose 3:ℝ)*p^3+
      (N*((p*R)^3/3+p^2*R/2)+(T-N)*p^2*(R:ℝ)^2/2)+
      (T*p^2/2)*((2*R+E)*e+16*p*f*S₃)≤
    4*A*sqrt n/d^2+(4*A^3/3+B*A^2/2)*(n/d^6)+A/2+8*B^2*d+((2*A+D)/2)/d*e := by
  have dp := zero_lt_one.trans_le d1
  let p := d/n
  have pn : 0≤p := div_nonneg dp.le np.le
  have vpos : 0≤16*p*f*S₃ := by positivity
  have counts := eligible_row_cost_bound R non ln pn nt tn higher miss ep en vpos
  obtain ⟨m,h,b,v,z,_⟩ := flat_queue_moment_scales (M₁:=0) np dp an bn (Nat.cast_nonneg R)
    fn kn le_rfl s3 rank cap rows budget (by positivity) power
  have root : sqrt (16*A^2*n/d^4)=4*A*sqrt n/d^2 := by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (by positivity)).mp
    rw [sq_sqrt (by positivity)]
    have sq := sq_sqrt np.le
    rw [div_pow,mul_pow]
    rw [sq]
    field_simp
    ring
  have sm := (sqrt_le_sqrt m).trans_eq root
  have dn : A/d≤A := by
    simpa only [div_one] using div_le_div_of_nonneg_left an zero_lt_one d1
  have pow := pow_le_pow_right₀ d1 (by decide : 6≤8)
  have loss := div_le_div_of_nonneg_left (show 0≤B*A^2*n by positivity) (pow_pos dp 6) pow
  have lin := mul_le_mul_of_nonneg_right v en
  dsimp only
  apply counts.trans
  change sqrt (16*n*(R:ℝ)^2*(d/n)^2)+n*(R:ℝ)^3*(d/n)^3+
    (n*((d/n*R)^3/3+(d/n)^2*R/2)+k*(d/n)^2*(R:ℝ)^2/2)+
    (n*(d/n)^2/2)*((2*R+E)*e+16*(d/n)*f*S₃)≤_
  rw [mul_add (n*(d/n)^2/2),←mul_assoc (n*(d/n)^2/2)]
  have b' := b.trans (add_le_add (add_le_add_left (div_le_div_of_nonneg_right dn (by norm_num : (0:ℝ)≤2)) _) (div_le_div_of_nonneg_right loss (by norm_num : (0:ℝ)≤2)))
  exact (add_le_add (add_le_add (add_le_add sm h) b') (add_le_add lin z)).trans_eq (by ring)

end GTAll.Quenched
