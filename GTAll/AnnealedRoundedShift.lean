import GTAll.AnnealedShiftedVariance

namespace GTAll.ERCenter
open Real

/-- The actual floor in the annealed window is within the standard-deviation
shift of the rounded center used by the finite variance identity, including
samples where the natural-number floor truncates to zero. -/
theorem actual_rounded_budget_difference {C w : ℝ} (cn : 0≤C) (wn : 0≤w) (x : ℝ) :
    |(roundedSeeds C:ℝ)-(⌊C+x*w⌋₊:ℕ)| ≤ |x| * w+2 := by
  have up : (roundedSeeds C:ℝ)≤C+1/2 := Nat.floor_le (by linarith : 0≤C+1/2)
  have lo : C+1/2<(roundedSeeds C:ℝ)+1 := Nat.lt_floor_add_one _
  have lower := Nat.lt_floor_add_one (C+x*w)
  have high := mul_le_mul_of_nonneg_right (le_abs_self x) wn
  have low := mul_le_mul_of_nonneg_right (neg_abs_le x) wn
  rw [abs_le]
  constructor
  · by_cases pos : 0≤C+x*w
    · have h := Nat.floor_le pos
      linarith only [lo,high,h]
    · rw [Nat.floor_of_nonpos (le_of_not_ge pos),Nat.cast_zero]
      have nn : 0≤(roundedSeeds C:ℝ) := Nat.cast_nonneg _
      linarith only [nn,mul_nonneg (abs_nonneg x) wn]
  · linarith only [up,lower,low]

end GTAll.ERCenter
