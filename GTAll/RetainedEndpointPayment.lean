import GTAll.RetainedRectangleInputs

namespace GTAll.Quenched

/-- The broad coefficient bands pay both derivative signs at the endpoints.
The large-B₀ condition is a fixed numerical inequality, expressed by mlo.
All lower bounds on d are independent of the frozen environment. -/
theorem retained_endpoint_payment {L M s γ t H d lo hi g T mlo mhi : ℝ}
    (Hp : 0<H) (dp : 0<d) (lop : 0<lo) (_hip : 0≤hi) (gp : 0≤g) (mp : 0<mlo)
    (lp : 1/2≤L) (γp : 0≤γ) (tg : γ≤g) (tH : t*H≤T)
    (lower : lo*d≤s) (upper : s≤hi*d)
    (lowM : mlo/(H*d^2)≤M) (highM : M≤mhi/(H*d^2))
    (largeB : 4<mlo*lo^2) (largeD : 2*T≤lo*d) (largeD' : 2*mhi*g*hi<d) :
    t*H≤s/2 ∧ M*(γ*(H/L))*s<1 ∧ 1<M*(s*H/2)*(s/2) := by
  have den := mul_pos Hp (pow_pos dp 2)
  have Mn := (div_pos mp den).le.trans lowM
  have sn := (mul_pos lop dp).le.trans lower
  have Lp : 0<L := by linarith only [lp]
  have μp : 0≤mhi/(H*d^2) := Mn.trans highM
  have half : H/L≤2*H := by
    rw [div_le_iff₀ Lp]
    linarith only [mul_le_mul_of_nonneg_left lp Hp.le]
  have mass := mul_le_mul tg half (div_nonneg Hp.le Lp.le) gp
  have a := mul_le_mul highM mass (mul_nonneg γp (div_nonneg Hp.le Lp.le)) μp
  have b := mul_le_mul a upper sn (mul_nonneg μp (by positivity))
  have c := mul_le_mul lowM (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right lower Hp.le)
    (by norm_num : (0:ℝ)≤2)) (by positivity : 0≤lo*d*H/2) Mn
  have e := mul_le_mul c (div_le_div_of_nonneg_right lower (by norm_num : (0:ℝ)≤2))
    (by positivity : 0≤lo*d/2) (mul_nonneg Mn (by positivity))
  refine ⟨by linarith only [tH,largeD,lower],b.trans_lt ?_,lt_of_lt_of_le ?_ e⟩
  · rw [show mhi/(H*d^2)*(g*(2*H))*(hi*d)=2*mhi*g*hi/d by field_simp; ring]
    exact (div_lt_one dp).mpr largeD'
  · rw [show mlo/(H*d^2)*(lo*d*H/2)*(lo*d/2)=mlo*lo^2/4 by field_simp; ring]
    linarith only [largeB]

end GTAll.Quenched
