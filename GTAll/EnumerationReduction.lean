import GTAll.EnumerationError

namespace GTAll.Enumeration

open Set

/-- The five displayed terms in McKay–Wormald (1991), Lemma 5.1, page 379.
    This definition supplies no assertion about any graph probability. -/
noncomputable def mwExponent (L m₂ m₃ : ℝ) :=
  -m₂/(2*L)-m₂^2/(4*L^2)-m₂^2*m₃/(2*L^4)+m₂^4/(4*L^5)+m₃^2/(6*L^3)

/-- Exact conditional reduction of the external five-term expansion to the
    paper's two-term log estimate. The error coefficient 11/12 accounts for
    the three discarded explicit terms. The external expansion is a premise. -/
theorem expanded_log_error {L Δ m₂ m₃ ε C P : ℝ} (Lp : 0<L) (Dp : 1≤Δ)
    (m2 : m₂∈Icc 0 (L*Δ)) (m3 : m₃∈Icc 0 (L*Δ^2))
    (C0 : 0≤C) (eps : |ε|≤C*(Δ^3/L)) (expansion : P=Real.exp (mwExponent L m₂ m₃+ε)) :
    |Real.log P+(m₂/L)/2+(m₂/L)^2/4|≤(C+11/12)*(Δ^4/L) := by
  obtain ⟨a,b,c,d⟩ := remainder_terms Lp Dp m2 m3
  have bd := mul_le_mul_of_nonneg_left d C0
  have eps' := abs_le.mp (eps.trans bd)
  have z₁ : 0≤m₂^2*m₃/L^4 := div_nonneg (mul_nonneg (sq_nonneg _) m3.1) (by positivity)
  have z₂ : 0≤m₂^4/L^5 := by positivity
  have z₃ : 0≤m₃^2/L^3 := by positivity
  have identity : Real.log P+(m₂/L)/2+(m₂/L)^2/4=
      -(m₂^2*m₃/L^4)/2+(m₂^4/L^5)/4+(m₃^2/L^3)/6+ε := by
    rw [expansion,Real.log_exp]; unfold mwExponent
    field_simp; ring
  rw [identity,abs_le]; constructor <;> linarith [eps'.1,eps'.2]

end GTAll.Enumeration
