import GTAll.PhysicalSingleClockQuadratic
namespace GTAll.Clocks
open scoped NNReal
open MeasureTheory

/-- The one-jump counting process minus rate times its actual stopped age,
and the square of that martingale minus the same compensator. -/
theorem residual_count_compensator (m : ℕ) :
    let rate := (m:ℝ)+1
    let A := fun (t : ℝ≥0) (x : ℝ) => rate*min (t:ℝ) (max 0 x)
    let M := fun (t : ℝ≥0) (x : ℝ) => (if x≤t then (1:ℝ) else 0)-A t x
    Martingale M survivingClockFiltration (gapLaw m) ∧
      Martingale (fun t x => (M t x)^2-A t x) survivingClockFiltration (gapLaw m) := by
  intro rate A M
  let L := fun u : ℝ => -(rate*u)
  let J := fun u : ℝ => L u+1
  have id := residual_clock_martingale_and_bracket m 0 (fun _ => 1) continuous_const
  simp only [one_pow,mul_one,intervalIntegral.integral_const,sub_zero,smul_eq_mul,zero_sub] at id
  have one (t : ℝ≥0) (x : ℝ) : M t x=censoredValue J L t x := by
    by_cases hx : x≤(t:ℝ)
    · simp only [M,A,censoredValue,if_pos hx,min_eq_right (max_le t.coe_nonneg hx),J,L]
      ring
    · have low : (t:ℝ)≤max 0 x := (lt_of_not_ge hx).le.trans (le_max_right _ _)
      simp [M,A,L,censoredValue,hx,min_eq_left low]
  constructor
  · convert id.1 using 1
    funext t x
    rw [one]
    by_cases hx : x≤(t:ℝ) <;> simp [censoredValue,J,L,rate,hx,mul_comm]
  · convert id.2 using 1
    funext t x
    rw [one]
    by_cases hx : x≤(t:ℝ)
    · simp [A,censoredValue,J,L,rate,hx,min_eq_right (max_le t.coe_nonneg hx),mul_comm]
    · have low : (t:ℝ)≤max 0 x := (lt_of_not_ge hx).le.trans (le_max_right _ _)
      simp [A,censoredValue,J,L,rate,hx,min_eq_left low,mul_comm]
end GTAll.Clocks
