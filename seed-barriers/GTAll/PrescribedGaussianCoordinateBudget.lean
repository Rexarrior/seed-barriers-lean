import GTAll.PrescribedWindowGaussianScales

namespace GTAll.Prescribed
open Real

/-- Uniform in each integer cardinality at a fixed n. A bounded exact
coordinate forces a positive seed count, even if Λ diverges slowly. -/
theorem gaussian_coordinate_budget {n K b α X s : ℝ} (np : 0<n) (kp : 0<K) (bp : 0<b)
    (large : (4*(|X|+1))^2≤n*b^3/K)
    (lo : b^2/(4*K)≤α) (hi : α≤b^2/K)
    (coord : |(s-n*α)/sqrt (n*(b/K))|≤X) :
    0<s ∧ s≤(1+|X|)*n*b^2/K := by
  let w := sqrt (n*(b/K))
  have wp : 0<w := sqrt_pos.mpr (mul_pos np (div_pos bp kp))
  have ws : w^2=n*(b/K) := sq_sqrt (mul_nonneg np.le (div_nonneg bp.le kp.le))
  have bw : 4*(|X|+1)≤b*w := by
    apply (sq_le_sq₀ (by positivity) (mul_nonneg bp.le wp.le)).mp
    rw [mul_pow b w,ws]
    exact large.trans_eq (by ring)
  change |(s-n*α)/w|≤X at coord
  rw [abs_div,abs_of_pos wp,div_le_iff₀ wp] at coord
  have range := abs_le.mp coord
  have nb : n*b^2/K=(b*w)*w := by calc
    n*b^2/K=b*(n*(b/K)) := by ring
    _ = _ := by rw [←ws]; ring
  have low : n*b^2/K/4≤n*α := (show n*b^2/K/4=n*(b^2/(4*K)) by ring).trans_le
    (mul_le_mul_of_nonneg_left lo np.le)
  have high : n*α≤n*b^2/K := (mul_le_mul_of_nonneg_left hi np.le).trans_eq (by ring)
  have bw₁ : 1≤b*w := by linarith only [bw,abs_nonneg X]
  have wbound : w≤n*b^2/K := nb ▸ le_mul_of_one_le_left wp.le bw₁
  have cost := mul_le_mul_of_nonneg_right bw wp.le
  have e := mul_le_mul_of_nonneg_right (le_abs_self X) wp.le
  have xmax := mul_le_mul_of_nonneg_left wbound (abs_nonneg X)
  rw [←nb] at cost
  refine ⟨by nlinarith only [wp,cost,e,range.1,low],?_⟩
  calc s ≤ n*b^2/K+|X| *(n*b^2/K) := by linarith only [e,xmax,range.2,high]
       _ = _ := by ring
end GTAll.Prescribed
