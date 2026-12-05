import Mathlib.Data.Complex.ExponentialBounds
import GTAll.UniformCompletedPairing
import GTAll.ClockTileTimes
import GTAll.RareIndicatorCount
import GTAll.ClockJumps

namespace GTAll.Clocks
open Finset MeasureTheory GTAll.Endpoints GTAll.ClockQueue
open scoped Classical
set_option autoImplicit false

/-- The whole supply of physical end clocks expiring by time h dominates the
    number of actual pairing jumps. Its exact product law gives the overflow
    estimate at the prescribed cap without a separate Poisson process. -/
theorem expired_supply {m M : ℕ} {h : ℝ} (hp : 0≤h) (cap : 4*M*h≤(m:ℝ)) :
    (Measure.pi (fun _ : Fin M => lifetime)).real {w | m≤(expiredSet w h).card}≤Real.exp (-(m:ℝ)/2) := by
  let P := fun _ : Fin M => lifetime
  let f := fun _ : Fin M => expired h
  have Q := rare_rows P f (fun _ => expired_measurable h) (m:ℝ)
  have prob : lifetime.real {x | expired h x=true}=hitProb h := by
    rw [←expired_parameter hp]
    exact (congrArg ENNReal.toReal (Measure.map_apply (expired_measurable h) (measurableSet_singleton true))).symm
  have size (w : Fin M → ℝ) : countTrue f w=((expiredSet w h).card:ℝ) := by
    rw [countTrue,expiredSet,Finset.card_filter]
    push_cast
    apply sum_congr rfl; intro i _
    by_cases hi : w i≤h <;> simp [f,expired,hi]
  have mean : expectedCount P f=M*hitProb h := by simp [expectedCount,P,f,prob]
  simp_rw [size] at Q
  rw [mean] at Q
  have hcap : hitProb h≤h := by unfold hitProb; linarith only [Real.add_one_le_exp (-h)]
  have z0 := (GTAll.ClockMargins.clock_time_hit hp).1.1
  have e := Real.exp_one_lt_d9
  apply (show _≤_ from ?_).trans (Q.trans (Real.exp_le_exp.mpr ?_))
  · apply measureReal_mono
    · intro w hw; exact_mod_cast hw
    · exact measure_ne_top _ _
  · have scale := mul_le_mul_of_nonneg_left hcap (Nat.cast_nonneg (α:=ℝ) M)
    have rate : Real.exp 1-1≤2 := by linarith
    nlinarith only [cap,scale,mul_le_mul_of_nonneg_right rate (mul_nonneg (Nat.cast_nonneg (α:=ℝ) M) z0)]
end GTAll.Clocks
