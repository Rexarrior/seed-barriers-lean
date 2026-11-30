import GTAll.PathSigns
import GTAll.ReferenceOriginalFactors
namespace GTAll.Path
open Finset MeasureTheory

noncomputable def runningGain (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => |x 0|
  | i+1 => running x (i+1)-running x i

theorem running_gain_nonneg (x : ℕ → ℝ) (j : ℕ) : 0≤runningGain x j := by
  cases j with
  | zero => exact abs_nonneg _
  | succ j => exact sub_nonneg.mpr (le_max_left _ _)

theorem running_gain_sum (x : ℕ → ℝ) (t : ℕ) : ∑ j∈range (t+1),runningGain x j=running x t := by
  induction t with
  | zero => simp [running,runningGain]
  | succ t ih => rw [sum_range_succ,ih,runningGain]; ring

theorem running_square_price (x : ℕ → ℝ) (t : ℕ) :
    (running x t)^2 ≤ ∑ j∈range (t+1),2*runningGain x j*|x j| := by
  induction t with
  | zero => simpa [running,runningGain,pow_two] using
      (show |x 0| *|x 0|≤2*|x 0| *|x 0| by nlinarith only [sq_nonneg |x 0|])
  | succ t ih =>
    rw [sum_range_succ,runningGain,running]
    rcases le_total |x (t+1)| (running x t) with h|h
    · simpa only [max_eq_left h,sub_self,mul_zero,zero_mul,add_zero] using ih
    · rw [max_eq_right h]
      nlinarith only [ih,sq_nonneg (|x (t+1)|-running x t)]

/-- Finite Doob L² from the conditional comparison at each running gain.
The bound uses no union over the length of the strip. -/
theorem running_second_moment {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → ℕ → ℝ) (t : ℕ)
    (step : ∀ j≤t,(∫ ω,runningGain (X ω) j*|X ω j| ∂P)≤∫ ω,runningGain (X ω) j*|X ω t| ∂P) :
    (∫ ω,(running (X ω) t)^2 ∂P)≤4*∫ ω,(X ω t)^2 ∂P := by
  let R ω := running (X ω) t
  have path := integral_mono (μ:=P) Integrable.of_finite Integrable.of_finite (fun ω => running_square_price (X ω) t)
  simp_rw [mul_assoc,integral_finset_sum _ (fun _ _ => Integrable.of_finite),integral_const_mul] at path
  have sumStep := sum_le_sum (s:=range (t+1)) (fun j hj =>
    mul_le_mul_of_nonneg_left (step j (by have := mem_range.mp hj; omega)) (by norm_num : (0:ℝ)≤2))
  have endEq : (∑ j∈range (t+1),2*∫ ω,runningGain (X ω) j*|X ω t| ∂P)=∫ ω,2*(R ω*|X ω t|) ∂P := by
    rw [←mul_sum,←integral_finset_sum _ (fun _ _ => Integrable.of_finite),←integral_const_mul]
    apply integral_congr_ae
    exact .of_forall (fun ω => by dsimp only; rw [←sum_mul,running_gain_sum])
  have young := integral_mono (μ:=P) Integrable.of_finite Integrable.of_finite
    (fun ω => (show 2*(R ω*|X ω t|)≤(1/2)*(R ω)^2+2*(X ω t)^2 by
      nlinarith only [sq_nonneg (R ω-2*|X ω t|),sq_abs (X ω t)]))
  rw [integral_add Integrable.of_finite Integrable.of_finite,integral_const_mul,integral_const_mul] at young
  change (∫ ω,(R ω)^2 ∂P)≤_
  have paid := path.trans (sumStep.trans_eq endEq)
  change (∫ ω,(R ω)^2 ∂P)≤_ at paid
  simp only [integral_const_mul] at paid young
  linarith only [paid,young]
end GTAll.Path
