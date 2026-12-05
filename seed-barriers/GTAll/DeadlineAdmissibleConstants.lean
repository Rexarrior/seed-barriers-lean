import GTAll.DeadlineManuscriptStatement

namespace GTAll.Service

/-- Explicit nonempty choices of the manuscript's sufficiently large or
small constants. Their admissibility does not depend on the size of the
graph, its realized coefficients, or the chosen exact seed set. -/
theorem deadline_admissible_constant_ranges {c q : ℝ} (cp : 0<c) (qp : 0<q) :
    ∃ B₁>0,∀ B≥B₁,0<B ∧ 4<(B*q/2)*(1/(2*c))^2 ∧
      ∃ J₁>3,∀ J≥J₁,3≤J ∧ 8*c≤q*(1/(2*c)/2)*(J-1)*B ∧
        ∃ a>0,∀ a₀≤a,a₀≤1/64 ∧ c*a₀≤1/64 := by
  let lo := 1/(2*c)
  have lp : 0<lo := by dsimp [lo]; positivity
  let B₁ := 16/(q*lo^2)
  have den := mul_pos qp (sq_pos_of_pos lp)
  have bp : 0<B₁ := div_pos (by norm_num) den
  refine ⟨B₁,bp,?_⟩
  intro B big
  have Bp := bp.trans_le big
  have price := (div_le_iff₀ den).mp big
  have broad : 4<(B*q/2)*lo^2 := by nlinarith only [price]
  let J₁ := 4+8*c/(q*(lo/2)*B)
  have denom := mul_pos (mul_pos qp (half_pos lp)) Bp
  have addp : 0<8*c/(q*(lo/2)*B) := div_pos (by positivity) denom
  have Jp : 3<J₁ := by dsimp only [J₁]; linarith only [addp]
  refine ⟨Bp,broad,J₁,Jp,?_⟩
  intro J jbig
  have cost : 8*c/(q*(lo/2)*B)≤J-1 := by change 4+_≤J at jbig; linarith only [jbig]
  have fin := (div_le_iff₀ denom).mp cost
  let a := min (1/64) (1/(64*c))
  have hp : 0<a := lt_min (by norm_num) (by positivity)
  refine ⟨Jp.le.trans jbig,fin.trans_eq (by ring),a,hp,?_⟩
  intro a₀ l
  have l' : a₀≤1/(64*c) := l.trans (min_le_right _ _)
  have val := mul_le_mul_of_nonneg_left l' cp.le
  exact ⟨l.trans (min_le_left _ _),val.trans_eq (by field_simp; ring)⟩

end GTAll.Service
