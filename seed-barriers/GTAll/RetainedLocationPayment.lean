import GTAll.DeadlineStationaryLocation
import GTAll.RetainedEndpointPayment

namespace GTAll.Quenched

/-- A center determined by the manuscript minimum is a fixed fraction of the
original rank window. Its mass and curvature correction are controlled by the
broad rectangle, uniformly in the environment and with the physical units. -/
theorem retained_location_payment {L M s γ t H d lo hi g T mlo mhi F k : ℝ}
    (Hp : 0<H) (d1 : 1≤d) (lop : 0<lo) (hip : 0<hi) (gp : 0≤g) (mp : 0<mlo)
    (mh : 0<mhi) (lp : 1/2≤L) (γp : 0≤γ) (tg : γ≤g) (tp : 0≤t) (tH : t*H≤T)
    (lower : lo*d≤s) (upper : s≤hi*d) (lowM : mlo/(H*d^2)≤M) (highM : M≤mhi/(H*d^2))
    (largeB : 4<mlo*lo^2) (largeD : 2*T≤lo*d) (largeD' : 2*mhi*g*hi<d)
    (size : 16*T≤mlo*lo^3*d) (center : RetainedCenter L M s γ t H k F) :
    let ρ := retainedMass s (γ*k) t F
    F∈Set.Ioo 0 H ∧ M*ρ*(s-t*F)=1 ∧ (lo/2)*d≤s-t*F ∧
      0≤ρ ∧ ρ≤2*H*d/(mlo*lo) ∧ t*ρ≤((lo/2)*d)^2/2 ∧ H/(mhi*hi*(hi+2*g))≤F := by
  let ρ := retainedMass s (γ*k) t F
  have dp : 0<d := zero_lt_one.trans_le d1
  have Lp : 0<L := by linarith only [lp]
  have sp := (mul_pos lop dp).trans_le lower
  have den := mul_pos Hp (pow_pos dp 2)
  have Mp := (div_pos mp den).trans_le lowM
  obtain ⟨early,left,right⟩ := retained_endpoint_payment Hp dp lop hip.le gp mp lp γp tg tH lower upper
    lowM highM largeB largeD largeD'
  obtain ⟨inner,stat⟩ := retained_center_stationary Lp Mp sp γp tp Hp early left right center
  have smallt := mul_le_mul_of_nonneg_left inner.2.le tp
  have base := stationary_location_bounds sp tp Mp γp Lp center.1 inner.1.le (smallt.trans early)
    center.2.2.1 stat
  obtain ⟨loρ,hiρ,loF,_,_⟩ := base
  have ρp : 0≤ρ := (by positivity : 0≤1/(M*s)).trans loρ
  have loS := mul_le_mul lowM lower (mul_pos lop dp).le Mp.le
  have rhoUpper : ρ≤2*H*d/(mlo*lo) := by
    apply hiρ.trans
    apply (div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤2)
      (mul_pos (div_pos mp den) (mul_pos lop dp)) loS).trans_eq
    field_simp
    ring
  have tρ : t*ρ≤((lo/2)*d)^2/2 := by
    have tmax := (le_div_iff₀ Hp).mpr tH
    have bound := mul_le_mul tmax rhoUpper ρp ((div_nonneg ((mul_nonneg tp Hp.le).trans tH) Hp.le))
    apply bound.trans
    rw [show T/H*(2*H*d/(mlo*lo))=(2*T*d)/(mlo*lo) by field_simp; ring,
      div_le_iff₀ (mul_pos mp lop)]
    nlinarith only [mul_le_mul_of_nonneg_right size dp.le]
  have frac : γ/L≤2*g := by
    rw [div_le_iff₀ Lp]
    linarith only [tg,mul_le_mul_of_nonneg_left lp gp]
  have S : s+γ/L≤(hi+2*g)*d := by
    linarith only [upper,frac,mul_le_mul_of_nonneg_left d1 gp]
  have coeff := mul_le_mul (mul_le_mul highM upper sp.le (Mp.le.trans highM)) S
    (add_nonneg sp.le (div_nonneg γp Lp.le)) (mul_nonneg (Mp.le.trans highM) (mul_pos hip dp).le)
  have fcap : H/(mhi*hi*(hi+2*g))≤F := by
    apply le_trans _ loF
    apply le_trans _ (div_le_div_of_nonneg_left zero_le_one
      (mul_pos (mul_pos Mp sp) (add_pos_of_pos_of_nonneg sp (div_nonneg γp Lp.le))) coeff)
    have p₂ : 0<hi+2*g := by positivity
    exact le_of_eq (by field_simp; ring)
  exact ⟨inner,stat,by linarith only [smallt,tH,largeD,lower],ρp,rhoUpper,tρ,fcap⟩

end GTAll.Quenched
