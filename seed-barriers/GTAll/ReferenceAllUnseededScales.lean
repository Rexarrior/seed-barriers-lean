import GTAll.ReferenceAllUnseededPhysical
import GTAll.ERScale

namespace GTAll.Quenched
open Filter Topology Real

/-- Explicit choice of the outside cutoff constant and the service-rank
rounding give the required deterministic gap and O(d^5/n) tail price. -/
theorem unseeded_shortfall_scales {n d c L B S₂ S₃ : ℝ} (np : 0<n) (dp : 0<d) (cp : 0<c)
    (lp : 0≤L) (big : 8*c*(L+1)≤B) (degree : 8*B/c^2≤d)
    (size : 2≤B*n/d^4) (second : n/(2*c)≤S₂) (third : S₃≤2*n*d^2/c^3) :
    let f := ⌊B*n/d^4⌋₊
    let M := ⌊L*n/d^3⌋₊
    let e := n/d^3
    (M:ℝ)+e≤(d/n)*f*S₂-((d/n)*f)^2*S₃/2 ∧
      16*(d/n)*f*S₃/e^2≤(32*B/c^3)*d^5/n := by
  intro f M e
  have bp : 0<B := (mul_pos (mul_pos (by norm_num) cp) (by linarith : 0<L+1)).trans_le big
  have fp : (f:ℝ)≤B*n/d^4 := Nat.floor_le (by positivity)
  have fh : (B*n/d^4)/2≤(f:ℝ) := by linarith only [Nat.lt_floor_add_one (B*n/d^4),size]
  have pp := div_pos dp np
  have rate (a : ℝ) : d/n*(a*n/d^4)=a/d^3 := by field_simp; ring
  have lo : B/(2*d^3)≤d/n*(f:ℝ) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left fh pp.le)
    rw [show d/n*(B*n/d^4/2)=d/n*(B*n/d^4)/2 by ring,rate]; apply le_of_eq; ring
  have hi : d/n*(f:ℝ)≤B/d^3 := (mul_le_mul_of_nonneg_left fp pp.le).trans_eq (rate B)
  have linear := mul_le_mul lo second (div_nonneg np.le (by positivity)) (mul_nonneg pp.le (Nat.cast_nonneg f))
  have drift : B*n/(4*c*d^3)≤d/n*f*S₂ := (show B*n/(4*c*d^3)=B/(2*d^3)*(n/(2*c)) by ring).le.trans linear
  have sq := pow_le_pow_left₀ (mul_nonneg pp.le (Nat.cast_nonneg f)) hi 2
  have penalty : (d/n*f)^2*S₃/2≤B^2*n/(c^3*d^4) := by
    have h := mul_le_mul_of_nonneg_left third (sq_nonneg (d/n*f))
    have t := mul_le_mul_of_nonneg_right sq (by positivity : 0≤2*n*d^2/c^3)
    exact (div_le_div_of_nonneg_right (h.trans t) (by norm_num : (0:ℝ)≤2)).trans_eq (by field_simp; ring)
  have margin : B^2*n/(c^3*d^4)≤B*n/(8*c*d^3) := by
    have pay := (div_le_iff₀ (sq_pos_of_pos cp)).mp degree
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right pay (by positivity : 0≤B*n*c*d^3)]
  have cap := Nat.floor_le (div_nonneg (mul_nonneg lp np.le) (pow_nonneg dp.le 3))
  have room : (L+1)*n/d^3≤B*n/(8*c*d^3) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right big (by positivity : 0≤n*d^3)]
  constructor
  · change (M:ℝ)+n/d^3≤_
    linarith only [drift,penalty,margin,room,cap,
      show (L+1)*n/d^3=L*n/d^3+n/d^3 by ring,show B*n/(4*c*d^3)=2*(B*n/(8*c*d^3)) by ring]
  · have raw := (mul_le_mul_of_nonneg_left third (mul_nonneg pp.le (Nat.cast_nonneg f))).trans
      (mul_le_mul_of_nonneg_right hi (by positivity : 0≤2*n*d^2/c^3))
    have z := mul_le_mul_of_nonneg_left raw (by norm_num : (0:ℝ)≤16)
    apply (div_le_iff₀ (sq_pos_of_pos (div_pos np (pow_pos dp 3)))).mpr
    change 16*(d/n)*f*S₃≤(32*B/c^3)*d^5/n*(n/d^3)^2
    calc 16*(d/n)*f*S₃ = 16*(d/n*f*S₃) := by ring
         _ ≤ _ := z
         _ = _ := by field_simp; ring

end GTAll.Quenched
