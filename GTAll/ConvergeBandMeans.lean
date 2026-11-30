import GTAll.ConvergeCenters

namespace GTAll.Quenched

/-- Combining deterministic center comparison with both conditional
susceptibility estimates gives a uniform mean error in the moving band. -/
theorem conditional_band_centers {n d m c δ a b E₂ E₃ : ℝ}
    (np : 0<n) (dp : 0<d) (cp : 0<c) (ap : 0<a) (δp : 0<δ) (mn : 0≤m)
    (eq : δ=1-m*(d/n)) (lb : a≤d*δ) (ub : d*δ≤2*c) (band : |d*δ-c|≤b)
    (two : m/δ-E₂∈Set.Icc 0 (2/a^4*d^4))
    (three : m-δ^3*E₃∈Set.Icc 0 (3461*m*(d^4/(a^3*n)))) :
    |E₂/n-1/c|≤2/a^4*(d^4/n)+2*c/(d*a)+b/(a*c) ∧
    |E₃/(n*d^2)-1/c^3|≤3461/a^6*(d^4/n)+2*c/(d*a^3)+7*c^2*b/(a^3*c^3) := by
  have center := normalized_component_centers np dp cp ap δp eq lb ub band
  have twoBias : |E₂/n-(m/δ)/n|≤2/a^4*(d^4/n) := by
    rw [←sub_div,abs_div,abs_of_pos np,abs_sub_comm,abs_of_nonneg two.1]
    exact (div_le_div_of_nonneg_right two.2 np.le).trans_eq (by ring)
  let M := n*d^2
  have posM : 0<M := mul_pos np (pow_pos dp _)
  have md : m*d≤n := by
    have sub : m*(d/n)<1 := by linarith only [δp,eq]
    rw [←mul_div_assoc,div_lt_one np] at sub
    exact sub.le
  have pay : m/(M*δ^3)≤1/a^3 := by
    rw [div_le_div_iff₀ (mul_pos posM (pow_pos δp _)) (pow_pos ap _)]
    have first := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ap.le lb 3) mn
    have endb := mul_le_mul_of_nonneg_right md (mul_nonneg (sq_nonneg d) (pow_nonneg δp.le 3))
    dsimp only [M]
    nlinarith only [first,endb]
  have thirdBias : |E₃/M-(m/δ^3)/M|≤3461/a^6*(d^4/n) := by
    have id : E₃/M-(m/δ^3)/M=-(m-δ^3*E₃)/(M*δ^3) := by field_simp; ring
    rw [id,abs_div,abs_neg,abs_of_nonneg three.1,abs_of_pos (mul_pos posM (pow_pos δp _))]
    apply (div_le_div_of_nonneg_right three.2 (mul_nonneg posM.le (pow_nonneg δp.le _))).trans
    calc
      _ = (3461*(d^4/(a^3*n)))*(m/(M*δ^3)) := by ring
      _ ≤ (3461*(d^4/(a^3*n)))*(1/a^3) := mul_le_mul_of_nonneg_left pay (by positivity)
      _ = _ := by field_simp; ring
  constructor
  · linarith only [abs_sub_le (E₂/n) ((m/δ)/n) (1/c),twoBias,center.1]
  · change |E₃/M-1/c^3|≤_
    have hc : |(m/δ^3)/M-1/c^3|≤_ := center.2
    linarith only [abs_sub_le (E₃/M) ((m/δ^3)/M) (1/c^3),thirdBias,hc]

end GTAll.Quenched
