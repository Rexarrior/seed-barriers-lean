import GTAll.QueueEarlyMassEnvelope

namespace GTAll.Quenched

/-- The same deterministic scale bounds both the early retained mass and
the cap on the individual seed-profile error when total rank stays below R. -/
theorem cutoff_profile_prices {n d A B k S₂ S₃ f R : ℝ} (np : 0<n) (d1 : 1≤d)
    (bn : 0≤B) (kn : 0≤k) (s2 : 0≤S₂) (s3 : 0≤S₃)
    (two : S₂≤B*n) (three : S₃≤B*n*d^2) (rows : f≤B*n/d^4)
    (budget : k≤B*n/d^4) (rank : R≤A*(n/d^3)) :
    let K := (B+2*B^2+B^3)*(n/d^3)
    (∀ h : ℝ,0≤h → h≤f → |retainedMass (1+d/n*S₂) (S₂/n*k) ((d/n)^2*S₃) h|≤K) ∧
      R+(d/n)*f*S₂+K≤(A+B+3*B^2+B^3)*(n/d^3) := by
  have dp := zero_lt_one.trans_le d1
  have contact : d/n*f≤B/d^3 :=
    (mul_le_mul_of_nonneg_left rows (div_nonneg dp.le np.le)).trans_eq (by field_simp; ring)
  have term := mul_le_mul contact two s2 (div_nonneg bn (pow_pos dp _).le)
  refine ⟨fun h hn hf => early_mass_envelope np d1 bn kn hn s2 s3 two three (hf.trans rows) budget,?_⟩
  have pay : d/n*f*S₂≤B^2*(n/d^3) := term.trans_eq (by ring)
  apply (add_le_add_right (add_le_add rank pay) _).trans_eq
  ring

end GTAll.Quenched
