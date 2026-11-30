import GTAll.ERThresholdLaw
import GTAll.PrescribedLaw
import Mathlib.Data.Nat.Choose.Sum
namespace GTAll.Rows
open Finset MeasureTheory
open GTAll.ERCenter

/-- Alternating binomial formula for a finite difference of any order. -/
theorem all_forward_difference_atoms (g : ℕ → ℝ) (m u : ℕ) :
    (delta^[m] g) u=∑ i∈range (m+1),(m.choose i:ℝ)*((-1:ℝ)^(m-i)*g (u+i)) := by
  induction m generalizing u with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    change (delta^[m] g) (u+1)-(delta^[m] g) u=_
    rw [ih,ih,Finset.sum_choose_succ_mul (fun i j => (-1:ℝ)^j*g (u+i)) m]
    rw [←sum_add_distrib,←sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    have im : i≤m := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [show m+1-i=(m-i)+1 by omega,pow_succ,show u+1+i=u+(i+1) by omega]
    ring

/-- Exact (cubic-coeff) at every positive derivative order for both
physical transforms, expressed through the individual threshold atoms.
A zero-degree vertex makes zero contribution at every order. -/
theorem full_response_derivative_atoms {I : Type*} [Fintype I] (deg : I → ℕ) (d : ℝ)
    (ν : Measure ℕ) [IsProbabilityMeasure ν] (j : ℕ) :
    let g := thresholdCDF ν
    let a := ∑ i∈range (j+1),(j.choose i:ℝ)*((-1:ℝ)^(j-i)*ν.real {i+1})
    let M := GTAll.Prescribed.mean (fun v => ((deg v).descFactorial (j+2):ℝ))/d
    (delta^[j+1] g) 0=a ∧ iteratedDeriv (j+1) (fun z => GTAll.ERCenter.response g (d*z)) 0=d^(j+1)*a ∧
    iteratedDeriv (j+1) (GTAll.Prescribed.response deg d g) 0=M*a := by
  intro g a M
  have atom : (delta^[j+1] g) 0=a := by
    rw [Function.iterate_succ_apply,all_forward_difference_atoms]
    simp only [zero_add,g,cdf_step,a]
  have bounded (i) : |g i|≤1 := by
    change |ν.real (Set.Iic i)|≤1
    rw [abs_of_nonneg (measureReal_nonneg (μ:=ν) (s:=Set.Iic i))]
    exact measureReal_le_one
  have moment : GTAll.Prescribed.moment deg d (j+1)=M := by
    unfold GTAll.Prescribed.moment GTAll.Prescribed.weight M GTAll.Prescribed.mean
    rw [mul_div_assoc,div_eq_mul_inv,Finset.sum_mul,Finset.mul_sum]
    apply sum_congr rfl
    intro v _
    have eq : (deg v).descFactorial (j+2)=deg v*(deg v-1).descFactorial (j+1) := by
      cases h : deg v with
      | zero => simp
      | succ m => rw [Nat.succ_descFactorial_succ]; simp
    rw [eq,Nat.cast_mul]
    ring
  exact ⟨atom,by rw [response_jet_zero bounded,atom],by rw [GTAll.Prescribed.response_at_zero,moment,atom]⟩
end GTAll.Rows
