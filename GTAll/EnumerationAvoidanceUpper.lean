import GTAll.AvoidanceBound
namespace GTAll.Enumeration
open Finset MeasureTheory Real
variable {Ω I : Type*} [MeasurableSpace Ω] [DecidableEq I]

/-- Product upper bound from lower conditional atom masses on the same
avoidance history. The factors are never divided by the history mass. -/
theorem avoidance_upper_from_conditional_lower (P : Measure Ω) [IsProbabilityMeasure P]
    (E : I → Set Ω) (meas : ∀ i,MeasurableSet (E i)) (W : Finset I) (a : I → ℝ)
    (lower : ∀ T⊆W,∀ i∈W,i∉T → a i*P.real (avoids E T)≤P.real (E i∩avoids E T)) :
    P.real (avoids E W)≤exp (-(∑ i∈W,a i)) := by
  classical
  have go (S : Finset I) (sub : S⊆W) : P.real (avoids E S)≤exp (-(∑ i∈S,a i)) := by
    induction S using Finset.induction_on with
    | empty => simp [avoids]
    | @insert i T new ih =>
      have before : T⊆W := (subset_insert i T).trans sub
      have inc : avoids E (insert i T)=avoids E T \ E i := by
        ext z
        change (∀ j∈insert i T,z∉E j) ↔ ((∀ j∈T,z∉E j) ∧ z∉E i)
        simp only [forall_mem_insert]; exact and_comm
      have mass := measureReal_diff_add_inter (μ:=P) (s:=avoids E T) (meas i)
      rw [Set.inter_comm (avoids E T) (E i),←inc] at mass
      have paid := lower T before i (sub (mem_insert_self _ _)) new
      have step : P.real (avoids E (insert i T))≤(1-a i)*P.real (avoids E T) := by linarith only [mass,paid]
      have expb : 1-a i≤exp (-(a i)) := by linarith only [Real.add_one_le_exp (-(a i))]
      rw [sum_insert new,neg_add,exp_add]
      exact step.trans ((mul_le_mul_of_nonneg_right expb measureReal_nonneg).trans
        (mul_le_mul_of_nonneg_left (ih before) (exp_pos _).le))
  exact go W (Subset.refl _)
end GTAll.Enumeration
