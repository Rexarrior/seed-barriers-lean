import GTAll.DeadlineCappedRho
import GTAll.RetainedLocationPayment

namespace GTAll.Quenched

/-- The susceptibility band is absolute in S₂/n. Multiplying by c and
paying the curvature correction using tF≤T gives the two original relative
bands needed for the cap. The smallness conditions contain no sample data. -/
theorem refined_stationary_cap {n c q d ℓ M₂ S₂ S₃ F k a T : ℝ}
    (np : 0<n) (cp : 0<c) (qp : 0<q) (dp : 0<d) (l1 : 1≤ℓ)
    (small : a≤1/64) (smallc : c*a≤1/64)
    (sd : 64*c*(1+T)*ℓ^2≤d) (tFn : 0≤(d/n)^2*S₃*F) (tF : (d/n)^2*S₃*F≤T)
    (two : |M₂/(n*q)-1|≤a/ℓ^2) (sus : |S₂/n-1/c|≤a/ℓ^2)
    (stat : M₂*(d/n)^2*retainedMass (1+(d/n)*S₂) (S₂/n*k) ((d/n)^2*S₃) F*
      (1+(d/n)*S₂-(d/n)^2*S₃*F)=1) :
    |retainedMass (1+(d/n)*S₂) (S₂/n*k) ((d/n)^2*S₃) F-c*n/(q*d^3)|≤
      ((c*n/(q*d^3))/ℓ^2)/8 := by
  have lp : 0<ℓ := zero_lt_one.trans_le l1
  have le₂ := two.trans (div_le_div_of_nonneg_right small (sq_nonneg ℓ))
  have leS : |c*S₂/n-1|≤1/(64*ℓ^2) := by
    rw [show c*S₂/n-1=c*(S₂/n-1/c) by field_simp; ring,abs_mul,abs_of_pos cp]
    have bound := mul_le_mul_of_nonneg_left sus cp.le
    apply bound.trans
    rw [←mul_div_assoc]
    exact (div_le_div_of_nonneg_right smallc (sq_nonneg ℓ)).trans_eq (by ring)
  have rem : |(c/d)*(1-(d/n)^2*S₃*F)|≤1/(64*ℓ^2) := by
    have one : |1-(d/n)^2*S₃*F|≤1+T := by
      rw [abs_le]
      constructor <;> linarith only [tFn,tF]
    rw [abs_mul,abs_of_pos (div_pos cp dp)]
    apply (mul_le_mul_of_nonneg_left one (div_pos cp dp).le).trans
    rw [show c/d*(1+T)=c*(1+T)/d by ring,div_le_div_iff₀ dp (by positivity)]
    linarith only [sd]
  exact stationary_cap_from_refined_bands np cp qp dp l1 stat (le₂.trans_eq (by ring)) leS rem

/-- The displacement in service rank and the deterministic t₀ are compared
in their original units. This fixes J before the environment and sample. -/
theorem cap_displacement_payment {n d ℓ c q B J slope lo : ℝ}
    (np : 0<n) (dp : 0<d) (lp : 0<ℓ) (qp : 0<q) (Bp : 0<B)
    (one : 1≤J) (der : lo*d≤slope) (chooseJ : 8*c≤q*lo*(J-1)*B) :
    8*((c*n/(q*d^3))/ℓ^2)≤slope*((J-1)*((B*n/d^4)/ℓ^2)) := by
  have pos : 0≤(J-1)*((B*n/d^4)/ℓ^2) := mul_nonneg (sub_nonneg.mpr one) (by positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_right der pos)
  have price := mul_le_mul_of_nonneg_right chooseJ (show 0≤n/(q*d^3*ℓ^2) by positivity)
  convert price using 1 <;> field_simp <;> ring

end GTAll.Quenched
