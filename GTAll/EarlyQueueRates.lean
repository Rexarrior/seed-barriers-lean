import GTAll.CubicEndpointLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace GTAll.Quenched
open Filter Topology

/-- All five terms of the uniform queue bound tend to zero on the
    manuscript's open growth range, with varying q₂ up to one. The
    positivity and range restrictions are required only eventually. -/
theorem queue_remainder_vanishes {d q : ℕ → ℝ}
    (pos : ∀ᶠ n in atTop,0<d n) (qrange : ∀ᶠ n in atTop,q n∈Set.Icc 0 1)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ =>
      Real.sqrt ((d n)⁻¹)+Real.sqrt ((n:ℝ)/(d n)^9)+Real.sqrt ((d n)^5/n)+
        Real.sqrt (q n*(d n)^3/n)+(d n)^5/n) atTop (𝓝 0) := by
  have ns : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have growth : Tendsto d atTop atTop := by
    apply tendsto_atTop_mono' atTop _ ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<(9:ℝ)⁻¹)).comp ns)
    filter_upwards [pos,lower.eventually (gt_mem_nhds zero_lt_one)] with n hd h
    exact le_of_lt ((div_lt_one hd).mp h)
  have inverse : Tendsto (fun n => (d n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp growth
  have root (n k : ℕ) (hk : k≠0) : ((n:ℝ)^((k:ℝ)⁻¹))^k=(n:ℝ) := Real.rpow_inv_natCast_pow (Nat.cast_nonneg n) hk
  have nine (n : ℕ) : ((n:ℝ)^((9:ℝ)⁻¹))^9=(n:ℝ) := root n 9 (by decide)
  have seven (n : ℕ) : ((n:ℝ)^((7:ℝ)⁻¹))^7=(n:ℝ) := root n 7 (by decide)
  have term9 : Tendsto (fun n : ℕ => (n:ℝ)/(d n)^9) atTop (𝓝 0) := by
    simpa only [div_pow,nine,
      zero_pow (by decide : 9≠0)] using lower.pow 9
  have term7 : Tendsto (fun n : ℕ => (d n)^7/n) atTop (𝓝 0) := by
    simpa only [div_pow,seven,
      zero_pow (by decide : 7≠0)] using upper.pow 7
  have term5 : Tendsto (fun n : ℕ => (d n)^5/n) atTop (𝓝 0) := by
    have h := term7.mul (inverse.pow 2)
    simp only [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [pos] with n hd
    rw [show d n ^ 7=d n ^ 5*d n ^ 2 by ring,inv_pow]
    have cancel := mul_inv_cancel₀ (pow_ne_zero 2 hd.ne')
    linear_combination (d n^5/(n:ℝ))*cancel
  have term3 : Tendsto (fun n : ℕ => (d n)^3/n) atTop (𝓝 0) := by
    have h := term5.mul (inverse.pow 2)
    simp only [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [pos] with n hd
    rw [show d n ^ 5=d n ^ 3*d n ^ 2 by ring,inv_pow]
    have cancel := mul_inv_cancel₀ (pow_ne_zero 2 hd.ne')
    linear_combination (d n^3/(n:ℝ))*cancel
  have weighted : Tendsto (fun n : ℕ => q n*(d n)^3/n) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ term3
    · filter_upwards [pos,qrange] with n hp hq
      exact div_nonneg (mul_nonneg hq.1 (pow_nonneg hp.le _)) (Nat.cast_nonneg n)
    · filter_upwards [pos,qrange] with n hp hq
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
      exact mul_le_of_le_one_left (pow_nonneg hp.le _) hq.2
  simpa only [Real.sqrt_zero,zero_add] using
    (((inverse.sqrt.add term9.sqrt).add term5.sqrt).add weighted.sqrt).add term5

/-- The identical limit written with the manuscript's w_q and fractional
    powers, including a varying threshold-two probability. -/
theorem manuscript_queue_rate {d q : ℕ → ℝ}
    (pos : ∀ᶠ n in atTop,0<d n) (qrange : ∀ᶠ n in atTop,q n∈Set.Icc 0 1)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0)) :
    let w (n : ℕ) := Real.sqrt ((n:ℝ)/(q n*(d n)^3))
    Tendsto (fun n : ℕ => (d n)^(-(1/2):ℝ)+Real.sqrt n/(d n)^(9/2:ℝ)+
      Real.sqrt ((d n)^5/n)+(w n)⁻¹+(d n)^5/n) atTop (𝓝 0) := by
  refine (queue_remainder_vanishes pos qrange lower upper).congr' ?_
  filter_upwards [pos] with n hd
  have half : Real.sqrt ((d n)⁻¹)=(d n)^(-(1/2):ℝ) := by
    rw [Real.sqrt_inv,Real.rpow_neg hd.le,Real.sqrt_eq_rpow]
  have ninth : Real.sqrt ((d n)^9)=(d n)^(9/2:ℝ) := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_natCast (d n) 9,←Real.rpow_mul hd.le]
    norm_num
  have width : Real.sqrt (q n*(d n)^3/n)=(Real.sqrt ((n:ℝ)/(q n*(d n)^3)))⁻¹ := by
    rw [←Real.sqrt_inv,inv_div]
  change Real.sqrt ((d n)⁻¹)+Real.sqrt ((n:ℝ)/(d n)^9)+_+Real.sqrt (q n*(d n)^3/n)+_=_
  rw [half,Real.sqrt_div (Nat.cast_nonneg _) _,ninth,width]

end GTAll.Quenched
