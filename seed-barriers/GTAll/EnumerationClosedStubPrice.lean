import GTAll.EnumerationClosedStubSubset
namespace GTAll.Enumeration
open Finset MeasureTheory GTAll.Pairing
open scoped Classical

private def choices (k : ℕ) : ℝ := Nat.doubleFactorial (2*k-1)
private theorem choicesPositive (k : ℕ) : 0<choices k := by unfold choices; exact_mod_cast Nat.doubleFactorial_pos (2*k-1)
private theorem choicesSucc (k : ℕ) : choices (k+1)=(2*(k:ℝ)+1)*choices k := by
  cases k with
  | zero => norm_num [choices,Nat.doubleFactorial]
  | succ k =>
    simp only [choices,show 2*(k+1+1)-1=(2*(k+1)-1)+2 by omega,Nat.doubleFactorial_add_two,Nat.cast_mul]
    congr 1
    exact_mod_cast (show 2*(k+1)-1+2=2*(k+1)+1 by omega)

private theorem internalPrice (k l : ℕ) {z : ℝ} (zn : 0≤z)
    (upper : ∀ i<k,2*(i:ℝ)+1≤z*(2*((i+l:ℕ):ℝ)+1)) :
    choices k*choices l/choices (k+l)≤z^k := by
  induction k with
  | zero =>
    rw [Nat.zero_add,show choices 0=1 by norm_num [choices,Nat.doubleFactorial],one_mul,div_self (choicesPositive l).ne',pow_zero]
  | succ k ih =>
    have prev := ih (fun i hi => upper i (Nat.lt_succ_of_lt hi))
    have dp : 0<2*((k+l:ℕ):ℝ)+1 := by positivity
    have step := (div_le_iff₀ dp).mpr (upper k (Nat.lt_succ_self k))
    have real : choices (k+1)*choices l/choices (k+1+l) =
        ((2*(k:ℝ)+1)/(2*((k+l:ℕ):ℝ)+1))*(choices k*choices l/choices (k+l)) := by
      rw [show k+1+l=(k+l)+1 by omega,choicesSucc,choicesSucc]
      rw [mul_div_mul_comm]
      ring
    rw [real,pow_succ']
    exact mul_le_mul step prev (div_nonneg (mul_nonneg (choicesPositive k).le (choicesPositive l).le) (choicesPositive _).le) zn

/-- All endpoints of an even selected subset having internal mates costs
at most its fraction of the full population raised to half its size.
This upper bound includes configurations in which other pairs also lie
inside a larger observed vertex set. -/
theorem original_subset_internal_matching_price {E : Type*} [Fintype E] [DecidableEq E]
    [Nonempty (Perfect E)] [MeasurableSpace (Perfect E)] [DiscreteMeasurableSpace (Perfect E)]
    (S : Finset E) (k l : ℕ) (size : S.card=2*k) (total : Fintype.card E=2*(k+l)) :
    (PMF.uniformOfFintype (Perfect E)).toMeasure.real {f : Perfect E | ∀ x∈S,f.val x∈S} ≤
      ((S.card:ℝ)/Fintype.card E)^k := by
  have even : Even S.card := ⟨k,by omega⟩
  rw [closed_stub_subset_mass S even,size,total,show 2*(k+l)-2*k=2*l by omega]
  let z : ℝ := ((2*k:ℕ):ℝ)/(2*(k+l):ℕ)
  change choices k*choices l/choices (k+l)≤z^k
  apply internalPrice k l (by dsimp only [z]; positivity)
  intro i hi
  have nn : 0<(2*(k+l:ℕ):ℕ) := by omega
  have positive : 0<((2*(k+l):ℕ):ℝ) := by exact_mod_cast nn
  dsimp only [z]
  rw [div_mul_eq_mul_div,le_div_iff₀ positive]
  push_cast
  have bound : 2*(i:ℝ)+1≤2*(k:ℝ) := by exact_mod_cast (show 2*i+1≤2*k by omega)
  nlinarith only [mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg (α:=ℝ) l)]
end GTAll.Enumeration
