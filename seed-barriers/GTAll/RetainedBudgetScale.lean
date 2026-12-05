import GTAll.RetainedCenterExistence

namespace GTAll.Quenched

/-- The quadratic envelope at rank zero gives a positive lower multiple of
the true window for the root budget itself, uniformly on the rectangle.
The upper multiple follows directly from the vanishing of the minimum. -/
theorem retained_center_budget_scale {L M s γ t H k F c Z d m g : ℝ}
    (cen : RetainedCenter L M s γ t H k F) (Hp : 0<H) (d1 : 1≤d)
    (half : 1/2≤L) (one : L≤1) (Mn : 0≤M) (mmax : M≤m/(H*d^2))
    (gn : 0≤γ) (gmax : γ≤g) (cp : 0<c) (zp : 0<Z)
    (loc : H/Z≤F) (origin : c*F^2/H≤retainedQueue (L*k) M s (γ*k) t 0) :
    (c/(Z^2*(1+m*g^2)))*H≤k ∧ k≤2*H := by
  have dp := zero_lt_one.trans_le d1
  have den := mul_pos Hp (sq_pos_of_pos dp)
  have mn : 0≤m := by
    by_contra! neg
    exact (not_lt_of_ge (Mn.trans mmax)) (div_neg_of_neg_of_pos neg den)
  have k₀ := cen.1
  have zero := cen.2.2.1
  change L*k+M*(retainedMass s (γ*k) t F)^2/2-F=0 at zero
  have upper : k≤2*H := by
    linarith only [mul_le_mul_of_nonneg_right half k₀,zero,mul_nonneg Mn (sq_nonneg (retainedMass s (γ*k) t F)),cen.2.1.2]
  have dSq : 1≤d^2 := one_le_pow₀ d1
  have Mcap : M≤m/H := mmax.trans (div_le_div_of_nonneg_left mn Hp (le_mul_of_one_le_right Hp.le dSq))
  have mk : M*k≤2*m := (mul_le_mul Mcap upper k₀ (div_nonneg mn Hp.le)).trans_eq (by field_simp; ring)
  have mg := mul_le_mul mk (pow_le_pow_left₀ gn gmax 2) (sq_nonneg γ) (by positivity)
  have corr := mul_le_mul_of_nonneg_right mg k₀
  have slope := mul_le_mul_of_nonneg_right one k₀
  simp only [retainedQueue,retainedMass,mul_zero,zero_pow (by decide : 2≠0),zero_add,add_zero,zero_div,sub_zero] at origin
  have lower : c*F^2/H≤(1+m*g^2)*k := by nlinarith only [origin,corr,slope]
  have loc₂ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (div_pos Hp zp).le loc 2) cp.le) Hp.le
  have unit : 0<1+m*g^2 := by positivity
  refine ⟨?_,upper⟩
  have pay : (c*(H/Z)^2/H)/(1+m*g^2)≤k := (div_le_iff₀ unit).mpr ((loc₂.trans lower).trans_eq (mul_comm _ _))
  apply le_trans _ pay
  apply le_of_eq
  field_simp
  ring

end GTAll.Quenched
