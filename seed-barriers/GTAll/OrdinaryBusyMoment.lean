import GTAll.OrdinaryDominatingQueue
import Mathlib.MeasureTheory.Integral.Prod

namespace GTAll.Quenched
open Finset MeasureTheory Real
open Classical

/-- One-step exponential budget for a stopped finite queue. The row law is
arbitrary and each input row has its original independent distribution. -/
theorem finite_busy_exponential {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (μ : Measure A) [IsProbabilityMeasure μ] (children : A → ℕ) (θ u : ℝ)
    (un : 0≤u) (step : exp θ*(∫ a,exp (u*children a) ∂μ)≤exp u)
    (n q : ℕ) :
    (∫ x : Fin n → A,exp (θ*busyVisits (List.ofFn (fun i => children (x i))) q)
      ∂Measure.pi (fun _ : Fin n => μ))≤exp (u*q) := by
  induction n generalizing q with
  | zero => simp [busyVisits,Real.one_le_exp (mul_nonneg un (Nat.cast_nonneg q))]
  | succ n ih =>
    cases q with
    | zero => simp [List.ofFn_succ,busyVisits]
    | succ q =>
      let P := Measure.pi (fun _ : Fin n => μ)
      let split := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => A) (0 : Fin (n+1))
      let F (x : Fin (n+1) → A) := exp (θ*(busyVisits (List.ofFn (fun i => children (x i))) (q+1):ℕ))
      let tail (y : Fin n → A) (j : ℕ) := exp (θ*(busyVisits (List.ofFn (fun i => children (y i))) j:ℕ))
      have unpack (z : A × (Fin n → A)) : F (split.symm z)=exp θ*tail z.2 (q+children z.1) := by
        rcases z with ⟨a,y⟩
        simp [F,tail,split,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Fin.insertNth_zero',
          List.ofFn_succ,busyVisits,mul_add,exp_add]
      have changeLaw := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ)
        (0 : Fin (n+1))).symm split
      change (∫ x,F x ∂Measure.pi (fun _ : Fin (n+1) => μ))≤_
      rw [←changeLaw.integral_comp' F]
      simp_rw [unpack]
      rw [integral_prod _ Integrable.of_finite]
      have inner (a : A) : (∫ y,exp θ*tail y (q+children a) ∂P)≤exp θ*exp (u*(q+children a:ℕ)) := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (ih _) (exp_pos _).le
      apply (integral_mono (μ:=μ) Integrable.of_finite Integrable.of_finite inner).trans
      have factor (a : A) : exp θ*exp (u*(q+children a:ℕ))=exp (u*q)*(exp θ*exp (u*children a)) := by
        rw [Nat.cast_add,mul_add,exp_add]; ring
      simp_rw [factor]
      rw [integral_const_mul,integral_const_mul,Nat.cast_succ,mul_add,mul_one,exp_add]
      exact mul_le_mul_of_nonneg_left step (exp_pos _).le

end GTAll.Quenched
