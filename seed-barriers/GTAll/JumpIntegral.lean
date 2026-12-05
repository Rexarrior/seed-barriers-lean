import GTAll.ClockJumps
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace GTAll.ClockQueue

open MeasureTheory Set intervalIntegral

private theorem exp_derivative (x : ℝ) : HasDerivAt (fun y : ℝ => Real.exp (2*y)) (2*Real.exp (2*x)) x := by
  convert ((hasDerivAt_id x).const_mul (2:ℝ)).exp using 1; simp [mul_comm]

theorem exp_weight_integral (a b : ℝ) :
    ∫ s in a..b,2*Real.exp (2*s)=Real.exp (2*b)-Real.exp (2*a) := by
  exact integral_eq_sub_of_hasDerivAt (fun x _ => exp_derivative x) ((by fun_prop : Continuous (fun s : ℝ => 2*Real.exp (2*s))).intervalIntegrable _ _)

theorem weight_integrable (a t : ℝ) :
    IntervalIntegrable (fun s : ℝ => if a<s then 2*Real.exp (2*s) else 0) volume 0 t := by
  have cont : Continuous (fun s : ℝ => 2*Real.exp (2*s)) := by fun_prop
  rw [intervalIntegrable_iff]
  change IntegrableOn ((Ioi a).indicator (fun s : ℝ => 2*Real.exp (2*s))) _ _
  exact ((cont.intervalIntegrable 0 t).def'.indicator measurableSet_Ioi)

/-- Contribution of one positive partner stamp to the left-limit intensity integral.
    At an endpoint the right-continuous increment is retained in the jump sum. -/
theorem jump_weight_integral {a t : ℝ} (ha : 0≤a) (ht : 0≤t) :
    (∫ s in (0:ℝ)..t,if a<s then 2*Real.exp (2*s) else 0)=
    if a≤t then Real.exp (2*t)-Real.exp (2*a) else 0 := by
  let f := fun s : ℝ => 2*Real.exp (2*s)
  have cont : Continuous f := by dsimp [f]; fun_prop
  by_cases hit : a≤t
  · rw [if_pos hit]
    have eq : (fun s : ℝ => if a<s then 2*Real.exp (2*s) else 0)=
        fun s => f s-({x : ℝ | x≤a}.indicator f) s := by
      funext s; by_cases h : a<s
      · simp [f,Set.indicator_apply,h,not_le.mpr h]
      · simp [f,Set.indicator_apply,h,le_of_not_gt h]
    rw [eq]
    have ii : IntervalIntegrable ((Iic a).indicator f) volume 0 t :=
      intervalIntegrable_iff.mpr ((cont.intervalIntegrable 0 t).def'.indicator measurableSet_Iic)
    change (∫ s in (0:ℝ)..t,f s-(Iic a).indicator f s)=_
    rw [intervalIntegral.integral_sub (cont.intervalIntegrable 0 t) ii]
    have id := intervalIntegral.integral_indicator (f:=f) (μ:=volume) (show a∈Icc 0 t from ⟨ha,hit⟩)
    change (∫ s in (0:ℝ)..t,(Iic a).indicator f s)=(∫ s in (0:ℝ)..a,f s) at id
    rw [id]; dsimp [f]; rw [exp_weight_integral,exp_weight_integral]; ring
  · rw [if_neg hit]
    apply (intervalIntegral.integral_congr (g:=fun _ : ℝ => (0:ℝ)) ?_).trans (by simp)
    intro s hs
    simp [not_lt.mpr ((uIcc_of_le ht ▸ hs).2.trans (le_of_not_ge hit))]

end GTAll.ClockQueue
