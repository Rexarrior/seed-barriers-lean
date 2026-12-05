import GTAll.OrdinaryRootSecondIdentity

namespace GTAll.Quenched

/-- Scaled finite-population error from the physical second-moment identity.
Writing x=δE(T), s=δ³E(T²), P=p/δ³, the five losses pay one factor P.
The constants C3,C4 are uniform upper bounds for δ⁵E(T³), δ⁷E(T⁴). -/
theorem second_moment_scaled_error {δ p x s A B D P C3 C4 : ℝ}
    (dp : 0<δ) (d1 : δ≤1) (pn : 0≤p) (p1 : p≤1)
    (ratio : P=p/δ^3) (small : P≤1)
    (upper : x≤1) (gap : 1-x≤2*P)
    (An : 0≤A) (Bn : 0≤B) (Dn : 0≤D)
    (Amax : A≤2) (Bmax : B≤C3) (Dmax : D≤C4)
    (identity : s=δ+(1-δ)*(1-p)*x-P*δ*(1-p)*A-2*P*B-P^2*D) :
    0≤1-s ∧ 1-s≤(5+2*C3+C4)*P := by
  have nn : 0≤P := ratio ▸ div_nonneg pn (pow_nonneg dp.le _)
  have dx : 0≤1-δ := sub_nonneg.mpr d1
  have px : 0≤1-p := sub_nonneg.mpr p1
  have pP : p≤P := by
    rw [ratio]; apply (le_div_iff₀ (pow_pos dp 3)).mpr
    exact mul_le_of_le_one_right pn (pow_le_one₀ dp.le d1)
  have leading : (1-δ)*(1-p)*x≤1-δ := by
    apply (mul_le_of_le_one_right (mul_nonneg dx px) upper).trans
    exact mul_le_of_le_one_right dx (sub_le_self _ pn)
  constructor
  · rw [identity]; nlinarith only [leading,mul_nonneg (mul_nonneg (mul_nonneg nn dp.le) px) An,
      mul_nonneg nn Bn,mul_nonneg (sq_nonneg P) Dn]
  · have m1 := mul_le_of_le_one_left (sub_nonneg.mpr upper) (sub_le_self 1 dp.le)
    have m2 : (1-δ)*p*x≤P := by
      apply (mul_le_of_le_one_right (mul_nonneg dx pn) upper).trans
      exact (mul_le_of_le_one_left pn (sub_le_self _ dp.le)).trans pP
    have m3 : P*δ*(1-p)*A≤2*P := by
      apply (mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_right (mul_nonneg nn dp.le) (sub_le_self _ pn)).trans (mul_le_of_le_one_right nn d1)) An).trans
      simpa only [mul_comm P 2] using mul_le_mul_of_nonneg_left Amax nn
    have m4 := mul_le_mul_of_nonneg_left Bmax nn
    have m5 : P^2*D≤P*C4 :=
      (mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg nn (sub_nonneg.mpr small)] : P^2≤P) Dn).trans
        (mul_le_mul_of_nonneg_left Dmax nn)
    nlinarith only [identity,m1,m2,m3,m4,m5,gap]

end GTAll.Quenched
