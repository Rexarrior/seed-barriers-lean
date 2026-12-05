import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace GTAll.Quenched

/-- Error in the exact edge-probability conversion for the Erdős–Rényi
    graph process. Uniform throughout the sparse range, including p=0. -/
theorem ordinary_graph_time_error {p : ℝ} (_hp : 0≤p) (half : p≤1/2) :
    let t := -Real.log (1-p)
    1-Real.exp (-t)=p ∧ 0≤t-p ∧ t-p≤2*p^2 := by
  have pos : 0<1-p := by linarith
  have lo := Real.log_le_sub_one_of_pos pos
  have hi := Real.one_sub_inv_le_log_of_pos pos
  have frac : (1-p)⁻¹-1-p=p^2/(1-p) := by field_simp; ring
  have bound : p^2/(1-p)≤2*p^2 := by
    apply (div_le_iff₀ pos).mpr
    nlinarith [mul_nonneg (sq_nonneg p) (show 0≤1-2*p by linarith)]
  change 1-Real.exp (-(-Real.log (1-p)))=p ∧ 0≤-Real.log (1-p)-p ∧ -Real.log (1-p)-p≤2*p^2
  refine ⟨by rw [neg_neg,Real.exp_log pos]; ring,by linarith,?_⟩
  linarith [frac,bound]

/-- On the admissible count band, changing p to t=-log(1-p) costs at
    most 2d/n in the denominator and at most 2d²/(a n) relatively,
    uniformly over the ordinary count m. -/
theorem ordinary_graph_time_band (n m : ℕ) {a d : ℝ}
    (hn : 0<(n:ℝ)) (hd : 0<d) (ha : 0<a) (sparse : d/(n:ℝ)≤1/2)
    (count : (m:ℝ)≤n/d) (band : a/d≤1-m*(d/n)) :
    let p := d/(n:ℝ)
    let δ := 1-m*p
    let t := -Real.log (1-p)
    0≤m*(t-p) ∧ m*(t-p)≤2*d/n ∧
    |(1-m*t)/δ-1|≤2*d^2/(a*n) := by
  let p := d/(n:ℝ)
  let δ := 1-m*p
  let t := -Real.log (1-p)
  have h := ordinary_graph_time_error (div_nonneg hd.le hn.le) sparse
  have low : 0≤(m:ℝ)*(t-p) := mul_nonneg (Nat.cast_nonneg _) h.2.1
  have me : (m:ℝ)*(t-p)≤2*d/n := by
    calc
      _ ≤ (m:ℝ)*(2*p^2) := mul_le_mul_of_nonneg_left h.2.2 (Nat.cast_nonneg _)
      _ ≤ ((n:ℝ)/d)*(2*p^2) := mul_le_mul_of_nonneg_right count (by positivity)
      _ = _ := by dsimp [p]; field_simp; ring
  have pos : 0<δ := lt_of_lt_of_le (div_pos ha hd) band
  have eq : (1-m*t)/δ-1 = -(m*(t-p))/δ := by field_simp [pos.ne']; dsimp [δ]; ring
  refine ⟨low,me,?_⟩
  change |(1-m*t)/δ-1|≤_
  rw [eq,abs_div,abs_neg,abs_of_nonneg low,abs_of_pos pos]
  apply (div_le_iff₀ pos).mpr
  calc
    _ ≤ 2*d/n := me
    _ = (2*d^2/(a*n))*(a/d) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left band (by positivity)

end GTAll.Quenched
