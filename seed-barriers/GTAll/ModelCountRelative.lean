import GTAll.ModelCountUniform

namespace GTAll.Quenched

/-- Multiplicative third-sum estimate as printed, with an actual signed
relative error including a zero count. No inverse of a zero count is needed. -/
theorem component_third_relative_form {m δ E e : ℝ} (mn : 0≤m) (dp : 0<δ) (en : 0≤e)
    (bound : m-δ^3*E∈Set.Icc 0 (m*e)) :
    ∃ r : ℝ,|r|≤e ∧ E=m*δ⁻¹^3*(1+r) := by
  by_cases zero : m=0
  · subst m
    have eq : δ^3*E=0 := by linarith only [bound.1,bound.2]
    have E₀ := (mul_eq_zero.mp eq).resolve_left (pow_ne_zero _ dp.ne')
    exact ⟨0,by simpa,by simp [E₀]⟩
  · let r := (δ^3*E-m)/m
    have mp := lt_of_le_of_ne mn (Ne.symm zero)
    refine ⟨r,?_,?_⟩
    · dsimp [r]; rw [abs_div,abs_of_pos mp,abs_sub_comm,abs_of_nonneg bound.1,div_le_iff₀ mp]
      simpa only [mul_comm e m] using bound.2
    · dsimp [r]; field_simp; ring

end GTAll.Quenched
