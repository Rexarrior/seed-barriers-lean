import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace GTAll.Revealment

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Bits (ι : Type*) := ι → Bool

noncomputable def weight (p : ℝ) (b : Bool) := if b then p else 1-p
noncomputable def bit (p : ℝ) (b : Bool) := ((if b then 1 else 0)-p)/Real.sqrt (p*(1-p))
noncomputable def mass (p : ι → ℝ) (b : Bits ι) := ∏ i, weight (p i) (b i)
noncomputable def expect (p : ι → ℝ) (f : Bits ι → ℝ) := ∑ b, mass p b*f b
noncomputable def character (p : ι → ℝ) (A : Finset ι) (b : Bits ι) :=
  ∏ i, if i∈A then bit (p i) (b i) else 1
noncomputable def coefficient (p : ι → ℝ) (f : Bits ι → ℝ) (A : Finset ι) :=
  expect p (fun x => f x*character p A x)
noncomputable def synthesis (p : ι → ℝ) (a : Finset ι → ℝ) (b : Bits ι) :=
  ∑ A,a A*character p A b

theorem bit_moments (p : ℝ) (hp : 0<p) (h1 : p<1) :
    (∑ b,weight p b)=1 ∧ (∑ b,weight p b*bit p b)=0 ∧
      (∑ b,weight p b*bit p b*bit p b)=1 := by
  have var : 0<p*(1-p) := mul_pos hp (sub_pos.mpr h1)
  have den := Real.sqrt_pos.mpr var
  have sq := Real.sq_sqrt var.le
  unfold bit
  generalize hs : Real.sqrt (p*(1-p))=s at den sq ⊢
  simp only [Fintype.sum_bool,weight,bit,Bool.false_eq_true,ite_false,ite_true,zero_sub]
  refine ⟨by ring,?_,?_⟩
  · field_simp [den.ne']; ring
  · field_simp [den.ne']; linear_combination -sq

theorem bit_kernel (p : ℝ) (hp : 0<p) (h1 : p<1) (u v : Bool) :
    weight p u*(1+bit p u*bit p v)=if u=v then 1 else 0 := by
  have var : 0<p*(1-p) := mul_pos hp (sub_pos.mpr h1)
  have den := Real.sqrt_pos.mpr var
  have sq := Real.sq_sqrt var.le
  unfold bit
  generalize hs : Real.sqrt (p*(1-p))=s at den sq ⊢
  cases u <;> cases v <;> simp only [weight,Bool.false_eq_true,ite_false,ite_true,zero_sub,
    Bool.true_eq_false,Bool.false_eq_true] <;> field_simp [den.ne'] <;>
    first | linear_combination (-p)*sq | linear_combination p*sq |
      linear_combination (1-p)*sq | linear_combination (p-1)*sq


theorem product_expect (p : ι → ℝ) (f : ι → Bool → ℝ) :
    expect p (fun b => ∏ i,f i (b i))=∏ i,∑ x,weight (p i) x*f i x := by
  simp only [expect,mass,← Finset.prod_mul_distrib,Fintype.prod_sum]

theorem orthogonality (p : ι → ℝ) (hp : ∀ i,0<p i ∧ p i<1) (A B : Finset ι) :
    expect p (fun b => character p A b*character p B b)=if A=B then 1 else 0 := by
  have f (i : ι) := bit_moments (p i) (hp i).1 (hp i).2
  simp only [character,← prod_mul_distrib]
  rw [product_expect p (fun i x => (if i∈A then bit (p i) x else 1)*(if i∈B then bit (p i) x else 1))]
  have loc (i : ι) : (∑ x : Bool,weight (p i) x*((if i∈A then bit (p i) x else 1)*
      (if i∈B then bit (p i) x else 1)))=if (i∈A ↔ i∈B) then 1 else 0 := by
    by_cases a : i∈A <;> by_cases b : i∈B <;> simp only [a,b,ite_true,ite_false,true_iff,
      false_iff,not_true_eq_false,not_false_eq_true,mul_one,one_mul,← mul_assoc] <;>
      first | exact (f i).1 | exact (f i).2.1 | exact (f i).2.2
  simp_rw [loc]
  rw [Fintype.prod_boole]
  congr 1
  exact propext ⟨fun h => Finset.ext h, fun e i => e ▸ Iff.rfl⟩

theorem completeness (p : ι → ℝ) (hp : ∀ i,0<p i ∧ p i<1) (x y : Bits ι) :
    mass p x*(∑ A,character p A x*character p A y)=if x=y then 1 else 0 := by
  have ch (A : Finset ι) (b : Bits ι) : character p A b=∏ i∈A,bit (p i) (b i) := by
    simp [character,Fintype.prod_ite_mem]
  have sum : (∑ A,character p A x*character p A y)=∏ i,(1+bit (p i) (x i)*bit (p i) (y i)) := by
    simp only [ch,← prod_mul_distrib,add_comm (1:ℝ) _,Fintype.prod_add,prod_const_one,mul_one]
  rw [sum,mass,← prod_mul_distrib]
  simp_rw [bit_kernel _ (hp _).1 (hp _).2]
  rw [Fintype.prod_boole]
  congr 1
  exact propext ⟨fun h => funext h, fun h i => congrFun h i⟩

theorem fourier_inversion (p : ι → ℝ) (hp : ∀ i,0<p i ∧ p i<1) (f : Bits ι → ℝ) (y : Bits ι) :
    synthesis p (coefficient p f) y=f y := by
  simp only [synthesis,coefficient,expect,sum_mul]
  rw [sum_comm (s:=univ (α:=Finset ι)) (t:=univ (α:=Bits ι))]
  calc
    _ = ∑ x,f x*(mass p x*∑ A,character p A x*character p A y) := by
      apply sum_congr rfl; intro x _
      simp only [mul_sum]; apply sum_congr rfl; intro A _; ring
    _ = _ := by simp only [completeness p hp]; simp

theorem parseval_pair (p : ι → ℝ) (hp : ∀ i,0<p i ∧ p i<1) (a b : Finset ι → ℝ) :
    expect p (fun x => synthesis p a x*synthesis p b x)=∑ A,a A*b A := by
  simp only [expect,synthesis,sum_mul,mul_sum]
  calc
    _ = ∑ A,∑ B,a A*b B*expect p (fun x => character p A x*character p B x) := by
      simp only [expect,mul_sum]
      conv_rhs => rw [sum_comm]
      rw [sum_comm (s:=univ (α:=Bits ι)) (t:=univ (α:=Finset ι))]
      apply sum_congr rfl; intro A _
      rw [sum_comm (s:=univ (α:=Bits ι)) (t:=univ (α:=Finset ι))]
      apply sum_congr rfl; intro B _
      apply sum_congr rfl; intro x _; ring
    _ = _ := by simp [orthogonality p hp]

end GTAll.Revealment
