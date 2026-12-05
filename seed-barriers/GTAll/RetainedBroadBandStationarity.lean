import GTAll.RetainedLocationPayment
namespace GTAll.Quenched
open Set Real Filter Topology

/-- Appendix A, (ae-stationarity), on the full broad moment bands.
The degree cutoff is uniform over the population, the environment and
the center. The constants for the error and both comparisons of the
reference mass use only the fixed bands and the fixed cutoff multiplier. -/
theorem broad_band_stationarity_ratio {q lo hi T A B : ℝ} (qp : 0<q) (lop : 0<lo) (hip : 0<hi)
    (_Tn : 0≤T) (Bp : 0<B) (large : 4<(B*q/2)*lo^2) :
    ∀ᶠ d : ℝ in atTop,∀ (n O n₂ S₂ S₃ k F : ℝ),0<n → O≤A*n/d →
      n*q/2≤n₂ → n₂≤n → lo*n≤S₂ → S₂≤hi*n → 0≤S₃ → S₃≤T*n*d^2 →
      let p := d/n
      let H := B*n/d^4
      let s := 1+p*S₂
      let γ := S₂/n
      let t := p^2*S₃
      let M := n₂*p^2
      let L := (n-O)/n
      let ρ := retainedMass s (γ*k) t
      RetainedCenter L M s γ t H k F →
      F∈Ioo 0 H ∧ M*ρ F*deriv ρ F=1 ∧ M*ρ F*s=s/(s-t*F) ∧
      |M*ρ F*s-1|≤(2*(B*T)/lo)/d ∧
      n/((1+hi)*d^3)≤ρ F ∧ ρ F≤(4/(q*lo))*(n/d^3) := by
  let m := B*q/2
  let v := 1+hi
  have mp : 0<m := by dsimp only [m]; positivity
  have vp : 0<v := by dsimp only [v]; positivity
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (2*A),
    eventually_ge_atTop (2*(B*T)/lo),eventually_gt_atTop (2*B*hi*v),
    eventually_ge_atTop (16*(B*T)/(m*lo^3))] with d d1 od far endSlope correction
  intro n O n₂ S₂ S₃ k F np small low₂ high₂ lowS highS non₃ high₃ p H s γ t M L ρ center
  have dp := zero_lt_one.trans_le d1
  have Hp : 0<H := by dsimp only [H]; positivity
  have pp : 0<p := div_pos dp np
  have S₂n : 0≤S₂ := (mul_pos lop np).le.trans lowS
  have Ln : 1/2≤L := by
    have bound := small.trans (show A*n/d≤n/2 by
      apply (div_le_iff₀ dp).mpr; linarith only [mul_le_mul_of_nonneg_right od np.le,mul_comm d n])
    dsimp only [L]; apply (le_div_iff₀ np).mpr; linarith
  have γn : 0≤γ := div_nonneg S₂n np.le
  have γmax : γ≤hi := (div_le_iff₀ np).mpr highS
  have tn : 0≤t := mul_nonneg (sq_nonneg _) non₃
  have capT : t*H≤B*T := by
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left high₃ (sq_nonneg p)) Hp.le).trans_eq
    dsimp only [p,H]; field_simp; ring
  have low : lo*d≤s := by
    have z := mul_le_mul_of_nonneg_left lowS pp.le
    dsimp only [s]
    rw [show p*(lo*n)=lo*d by dsimp only [p]; field_simp; ring] at z
    exact z.trans (le_add_of_nonneg_left zero_le_one)
  have high : s≤v*d := by
    have z := mul_le_mul_of_nonneg_left highS pp.le
    rw [show p*(hi*n)=hi*d by dsimp only [p]; field_simp; ring] at z
    dsimp only [s,v]; linarith only [z,d1]
  have lowM : m/(H*d^2)≤M := by
    apply le_trans _ (mul_le_mul_of_nonneg_right low₂ (sq_nonneg p))
    apply le_of_eq; dsimp only [m,H,p]; field_simp; ring
  have highM : M≤B/(H*d^2) := by
    apply (mul_le_mul_of_nonneg_right high₂ (sq_nonneg p)).trans_eq
    dsimp only [H,p]; field_simp; ring
  have data := retained_location_payment Hp d1 lop vp hip.le mp Bp Ln γn γmax tn capT low high lowM highM large
    ((div_le_iff₀ lop).mp far |> fun h => by linarith only [h,mul_comm d lo]) endSlope
    (by have h := (div_le_iff₀ (mul_pos mp (pow_pos lop 3))).mp correction
        linarith only [h,mul_comm d (m*lo^3)]) center
  obtain ⟨inner,stationary,slope,nonmass,_,_,_⟩ := data
  have slopePos : 0<s-t*F := (mul_pos (half_pos lop) dp).trans_le slope
  have tp : 0≤t*F := mul_nonneg tn inner.1.le
  have tmax := (mul_le_mul_of_nonneg_left inner.2.le tn).trans capT
  have der : HasDerivAt ρ (s-t*F) F := by
    unfold ρ retainedMass
    convert ((((hasDerivAt_id F).const_mul s).add_const (γ*k)).sub
      ((((hasDerivAt_id F).pow 2).const_mul t).div_const 2)) using 1
    simp; ring
  have ratio : M*ρ F*s=s/(s-t*F) := by
    apply (eq_div_iff slopePos.ne').mpr
    calc M*ρ F*s*(s-t*F) = M*ρ F*(s-t*F)*s := by ring
         _ = s := by rw [stationary,one_mul]
  have err : |M*ρ F*s-1|≤(2*(B*T)/lo)/d := by
    rw [ratio,show s/(s-t*F)-1=t*F/(s-t*F) by field_simp [slopePos.ne'],abs_of_nonneg (div_nonneg tp slopePos.le)]
    apply (div_le_div₀ (tp.trans tmax) tmax (mul_pos (half_pos lop) dp) slope).trans_eq
    field_simp; ring
  have Mn : 0≤M := mul_nonneg ((div_pos (mul_pos np qp) (by norm_num)).le.trans low₂) (sq_nonneg _)
  have ml : (q/2)*d^2/n≤M := (show (q/2)*d^2/n=(n*q/2)*p^2 by dsimp only [p]; field_simp; ring).trans_le
    (mul_le_mul_of_nonneg_right low₂ (sq_nonneg p))
  have mu : M≤d^2/n := (mul_le_mul_of_nonneg_right high₂ (sq_nonneg p)).trans_eq
    (by dsimp only [p]; field_simp; ring)
  have bound := mul_le_mul mu ((sub_le_self s tp).trans high) slopePos.le (div_nonneg (sq_nonneg _) np.le)
  have lowBound := mul_le_mul ml slope (mul_pos (half_pos lop) dp).le Mn
  have equal : (M*(s-t*F))*ρ F=1 := by linear_combination stationary
  have e₁ := mul_le_mul_of_nonneg_right bound nonmass
  have e₂ := mul_le_mul_of_nonneg_right lowBound nonmass
  rw [equal] at e₁ e₂
  refine ⟨inner,by rw [der.deriv]; exact stationary,ratio,err,?_,?_⟩
  · apply (div_le_iff₀ (mul_pos vp (pow_pos dp 3))).mpr
    have paid := (le_div_iff₀ np).mp (show 1≤(ρ F*(v*d^3))/n by convert e₁ using 1; ring)
    simpa only [one_mul] using paid
  · have paid := (div_le_iff₀ np).mp (show (ρ F*(q*lo*d^3)/4)/n≤1 by convert e₂ using 1; ring)
    calc ρ F ≤ (4*n)/(q*lo*d^3) := (le_div_iff₀ (mul_pos (mul_pos qp lop) (pow_pos dp 3))).mpr (by linarith only [paid])
         _ = _ := by field_simp
end GTAll.Quenched
