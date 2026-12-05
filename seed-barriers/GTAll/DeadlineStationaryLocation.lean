import GTAll.DeadlineStationaryCurve

namespace GTAll.Quenched

/-- Location and budget scales derived directly from the zero and derivative
of the retained queue. No asymptotic locations or fitted coefficients enter. -/
theorem stationary_location_bounds {s t M γ L k F : ℝ} (sp : 0<s) (tp : 0≤t) (Mp : 0<M)
    (γp : 0≤γ) (lp : 0<L) (kn : 0≤k) (Fn : 0≤F) (early : t*F≤s/2)
    (zero : retainedQueue (L*k) M s (γ*k) t F=0)
    (stat : M*retainedMass s (γ*k) t F*(s-t*F)=1) :
    let ρ := retainedMass s (γ*k) t F
    1/(M*s)≤ρ ∧ ρ≤2/(M*s) ∧ 1/(M*s*(s+γ/L))≤F ∧ F≤4/(M*s^2) ∧ k≤F/L := by
  let ρ := retainedMass s (γ*k) t F
  have slope : 0<s-t*F := by linarith
  have id : ρ=1/(M*(s-t*F)) := (eq_div_iff (mul_pos Mp slope).ne').mpr (by change ρ*(M*(s-t*F))=1; change M*ρ*(s-t*F)=1 at stat; linarith only [stat])
  have lo : 1/(M*s)≤ρ := by
    rw [id]
    exact div_le_div_of_nonneg_left zero_le_one (mul_pos Mp slope)
      (mul_le_mul_of_nonneg_left (sub_le_self _ (mul_nonneg tp Fn)) Mp.le)
  have hi : ρ≤2/(M*s) := by
    rw [id,div_le_div_iff₀ (mul_pos Mp slope) (mul_pos Mp sp)]
    have half := mul_le_mul_of_nonneg_left early Mp.le
    linarith only [half]
  have a : 0≤M*ρ^2/2 := by positivity
  change L*k+M*ρ^2/2-F=0 at zero
  have kcap : k≤F/L := (le_div_iff₀' lp).mpr (by linarith only [zero,a])
  have rmax : ρ≤(s+γ/L)*F := by
    have base := mul_le_mul_of_nonneg_left kcap γp
    dsimp only [ρ,retainedMass]
    rw [show (s+γ/L)*F=s*F+γ*(F/L) by ring]
    nlinarith only [base,mul_nonneg tp (sq_nonneg F)]
  have flower : 1/(M*s*(s+γ/L))≤F := by
    rw [←div_div,div_le_iff₀ (add_pos_of_pos_of_nonneg sp (div_nonneg γp lp.le))]
    exact (lo.trans rmax).trans_eq (mul_comm _ _)
  have rmin : s*F/2≤ρ := by
    have lin := mul_le_mul_of_nonneg_right early Fn
    dsimp only [ρ,retainedMass]
    nlinarith only [lin,mul_nonneg γp kn,mul_nonneg sp.le Fn]
  have fcap : F≤4/(M*s^2) := by
    have price := (le_div_iff₀ (mul_pos Mp sp)).mp (rmin.trans hi)
    apply (le_div_iff₀ (mul_pos Mp (pow_pos sp 2))).mpr
    linarith only [price]
  exact ⟨lo,hi,flower,fcap,kcap⟩

end GTAll.Quenched
