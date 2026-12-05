import GTAll.RetainedCenterStationarity

namespace GTAll.Quenched

/-- Coefficient rectangle obtained from the manuscript's broad projected
bands. The constants use the actual B₀ and q₂, and are uniform if q₂ is
replaced by any fixed positive lower bound in the lower estimate. -/
theorem retained_rectangle_inputs {n d c q B M₁ M₂ S₂ S₃ : ℝ}
    (np : 0<n) (dp : 2≤d) (cp : 0<c) (_qp : 0<q) (Bp : 0<B)
    (count : 0≤1-M₁*(d/n)) (two : M₂∈Set.Icc (n*q/2) (3*n*q/2))
    (sus : S₂∈Set.Icc (n/(2*c)) (2*n/c)) (third : S₃∈Set.Icc (n*d^2/(2*c^3)) (2*n*d^2/c^3)) :
    let H := B*n/d^4
    let s := 1+(d/n)*S₂
    let γ := S₂/n
    let t := (d/n)^2*S₃
    let M := M₂*(d/n)^2
    let L := (n-M₁)/n
    0<H ∧ 1/2≤L ∧ 0≤γ ∧ γ≤2/c ∧ 0≤t ∧ t*H≤2*B/c^3 ∧
      (1/(2*c))*d≤s ∧ s≤(1+2/c)*d ∧
      (B*q/2)/(H*d^2)≤M ∧ M≤(3*B*q/2)/(H*d^2) := by
  have d₀ : 0<d := by linarith
  have p : 0<d/n := div_pos d₀ np
  have H : 0<B*n/d^4 := by positivity
  have den := mul_pos H (pow_pos d₀ 2)
  have bd : M₁*(d/n)≤1 := by linarith only [count]
  have scaled := div_le_div_of_nonneg_right bd d₀.le
  have frac : M₁*(d/n)/d=M₁/n := by field_simp; ring
  rw [frac] at scaled
  have half : 1/d≤1/2 := div_le_div_of_nonneg_left zero_le_one (by norm_num) dp
  have leaf : 1/2≤(n-M₁)/n := by rw [sub_div,div_self np.ne']; linarith only [scaled,half]
  have s₀ : 0≤S₂ := (by positivity : 0≤n/(2*c)).trans sus.1
  have t₀ : 0≤S₃ := (by positivity : 0≤n*d^2/(2*c^3)).trans third.1
  dsimp only
  refine ⟨H,leaf,div_nonneg s₀ np.le,?_,mul_nonneg (sq_nonneg _) t₀,?_,?_,?_,?_,?_⟩
  · exact (div_le_div_of_nonneg_right sus.2 np.le).trans_eq (by field_simp; ring)
  · apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left third.2 (sq_nonneg _)) H.le).trans_eq
    field_simp
    ring
  · have bot := mul_le_mul_of_nonneg_left sus.1 p.le
    rw [show d/n*(n/(2*c))=(1/(2*c))*d by field_simp] at bot
    linarith
  · have top := mul_le_mul_of_nonneg_left sus.2 p.le
    rw [show d/n*(2*n/c)=(2/c)*d by field_simp; ring] at top
    linarith only [top,dp]
  · rw [div_le_iff₀ den]
    have w := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right two.1 (sq_nonneg (d/n))) den.le
    convert w using 1
    field_simp
    ring
  · rw [le_div_iff₀ den]
    have w := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right two.2 (sq_nonneg (d/n))) den.le
    convert w using 1
    field_simp
    ring

end GTAll.Quenched
