import GTAll.ReferenceTrueBudget
namespace GTAll.Quenched
open Real Filter Topology MeasureTheory GTAll.Marks

/-- A positive fraction of the observed center is enough to absorb any
fixed signed test shift once n ≥ d^7. All floor and upper-budget claims
are about the original row of n vertices. -/
theorem shifted_reference_budget_room {n : ℕ} {d q c k y : ℝ} (d1 : 1≤d) (qp : 0<q) (qu : q≤1)
    (size : d^7≤n) (test : 4*|y|≤c^2*d) (top : 2*c^2≤q*d^4) :
    let w := sqrt (n/(q*d^3))
    let h := c^2*n/(q*d^4)
    h/4≤k → k≤h → 0≤k+y*w ∧ ⌊k+y*w⌋₊≤n ∧
      |(((min ⌊k+y*w⌋₊ n:ℕ):ℝ)-k)/w-y|≤w⁻¹ := by
  intro w h lo hi
  have dp : 0<d := zero_lt_one.trans_le d1
  have np : 0<(n:ℝ) := (pow_pos dp 7).trans_le size
  have den := mul_pos qp (pow_pos dp 3)
  have wp : 0<w := sqrt_pos.mpr (div_pos np den)
  have ws : w^2=(n:ℝ)/(q*d^3) := sq_sqrt (div_nonneg np.le den.le)
  have dw : d^2≤w := by
    have l : (d^2)^2≤w^2 := by
      rw [ws,le_div_iff₀ den]
      calc (d^2)^2*(q*d^3)=q*d^7 := by ring
           _ ≤ d^7 := mul_le_of_le_one_left (pow_nonneg dp.le _) qu
           _ ≤ _ := size
    nlinarith only [l,wp,sq_nonneg d]
  have scaling : h*d=c^2*w^2 := by
    dsimp only [h]
    rw [ws]
    field_simp [dp.ne',qp.ne']
    ring
  have protect : |y| *w≤h/4 := by
    have a := mul_le_mul_of_nonneg_right test dp.le
    have b := mul_le_mul_of_nonneg_left dw (sq_nonneg c)
    have t : 4*|y| *d≤c^2*w := by nlinarith only [a,b]
    have u := mul_le_mul_of_nonneg_right t wp.le
    exact (le_of_mul_le_mul_right (by nlinarith only [u,scaling] : |y| *w*d≤h/4*d) dp)
  have scale : |y*w|≤k := by rw [abs_mul,abs_of_pos wp]; exact protect.trans lo
  have cap : 2*h≤n := by
    dsimp only [h]
    rw [←mul_div_assoc,div_le_iff₀ (mul_pos qp (pow_pos dp 4))]
    nlinarith only [mul_le_mul_of_nonneg_left top np.le]
  have non : 0≤k+y*w := by linarith only [(abs_le.mp scale).1]
  have feasible : ⌊k+y*w⌋₊≤n := Nat.floor_le_of_le (by linarith only [(abs_le.mp scale).2,hi,cap])
  refine ⟨non,feasible,?_⟩
  rw [min_eq_left feasible,show (((⌊k+y*w⌋₊:ℕ):ℝ)-k)/w-y=(((⌊k+y*w⌋₊:ℕ):ℝ)-(k+y*w))/w by field_simp; ring,
    abs_div,abs_of_pos wp,abs_of_nonpos (sub_nonpos.mpr (Nat.floor_le non)),←one_div]
  exact div_le_div_of_nonneg_right (by linarith only [Nat.lt_floor_add_one (k+y*w)]) wp.le
end GTAll.Quenched
