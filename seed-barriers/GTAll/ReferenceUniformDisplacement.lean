import GTAll.ReferenceProjectedModulus
import GTAll.RetainedCenterExistence

namespace GTAll.Quenched
open Real Set

/-- The displacement error needed for the integer minimum is uniform
all the way to H. Stationarity is used at the real center and the
physical population deficit is kept in the bound. -/
theorem uniform_reference_displacement {L M s γ t k a F H h w m X : ℝ}
    (Mn : 0≤M) (gn : 0≤γ) (tn : 0≤t) (wn : 0≤w) (mp : 0<m) (Xn : 0≤X)
    (fc : F∈Icc 0 H) (hc : h∈Icc 0 H) (whole : 0≤s-t*H) (der : m≤s-t*F)
    (stat : M*retainedMass s (γ*k) t F*(s-t*F)=1) (budget : |a-k|≤X*w) :
    let β := M*retainedMass s (γ*k) t h
    |(a-k)*(L+γ*β-1)+M*γ^2*(a-k)^2/2|≤
      X*w*(|L-1|+γ*(1/m+M*s*H))+M*γ^2*(X*w)^2/2 := by
  intro β
  have dp := mp.trans_le der
  have mono := GTAll.Service.retained_coefficient_variation (b:=γ*k) Mn tn whole fc hc
  have sn : 0≤s := by linarith only [whole,mul_nonneg tn (fc.1.trans fc.2)]
  have dist : |h-F|≤H := abs_le.mpr ⟨by linarith only [hc.1,fc.2],by linarith only [fc.1,hc.2]⟩
  have α : M*retainedMass s (γ*k) t F=1/(s-t*F) := (eq_div_iff dp.ne').mpr stat
  have size : |β|≤1/m+M*s*H := by
    calc |β| = |(β-M*retainedMass s (γ*k) t F)+M*retainedMass s (γ*k) t F| := by rw [sub_add_cancel]
         _ ≤ |β-M*retainedMass s (γ*k) t F|+|M*retainedMass s (γ*k) t F| := abs_add_le .. 
         _ ≤ M*s*H+1/m := by
           apply add_le_add (mono.trans (mul_le_mul_of_nonneg_left dist (mul_nonneg Mn sn)))
           rw [α,abs_of_pos (one_div_pos.mpr dp)]
           exact one_div_le_one_div_of_le mp der
         _ = _ := add_comm _ _
  have b : |L+γ*β-1|≤|L-1|+γ*(1/m+M*s*H) := by
    rw [show L+γ*β-1=(L-1)+γ*β by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_nonneg gn]
    exact add_le_add_left (mul_le_mul_of_nonneg_left size gn) _
  have sq := pow_le_pow_left₀ (abs_nonneg _) budget 2
  rw [sq_abs] at sq
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_of_nonneg (show 0≤M*γ^2*(a-k)^2/2 by positivity)]
  exact add_le_add (mul_le_mul budget b (abs_nonneg _) (mul_nonneg Xn wn))
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left sq (mul_nonneg Mn (sq_nonneg _))) (by norm_num))

end GTAll.Quenched
