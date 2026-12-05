import GTAll.PrivateLayer
import GTAll.FourierEnergy

namespace GTAll.Revealment

open Finset MeasureTheory
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem variance_fourier (p : ι → ℝ) (hp : ∀ i,0<p i ∧ p i<1) (z : Bits ι → ℝ) :
    expect p (fun b => (z b-expect p z)^2)=∑ A,if A=∅ then 0 else (coefficient p z A)^2 := by
  let m := expect p z
  have unit := expectation_one p hp
  change (∑ b,mass p b*1)=1 at unit
  simp only [mul_one] at unit
  have center : expect p (fun b => (z b-m)^2)=expect p (fun b => (z b)^2)-m^2 := by
    simp only [expect,sub_sq,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]
    have two : (∑ b,mass p b*(2*z b*m))=2*m*m := by
      change _=2*m*∑ b,mass p b*z b
      rw [mul_sum]; apply sum_congr rfl; intro b _; ring
    rw [two,← sum_mul,unit]; ring
  have z0 : coefficient p z ∅=m := by simp [coefficient,character,m]
  rw [show expect p (fun b => (z b-expect p z)^2)=_ from center,parseval p hp z]
  rw [← add_sum_erase univ (fun A => (coefficient p z A)^2) (mem_univ (∅ : Finset ι)),
    ← add_sum_erase univ (fun A => if A=∅ then 0 else (coefficient p z A)^2) (mem_univ ∅),z0]
  simp only [if_true,zero_add,add_sub_cancel_left]
  apply sum_congr rfl; intro A h; rw [if_neg (mem_erase.mp h).1]

theorem coefficient_subtract (p : ι → ℝ) (z y : Bits ι → ℝ) (A : Finset ι) :
    coefficient p (fun b => z b-y b) A=coefficient p z A-coefficient p y A := by
  simp [coefficient,expect,sub_mul,mul_sub,sum_sub_distrib]

theorem band_estimate (p : ι → ℝ) (hp : ∀ i,0<p i ∧ p i<1) (z y : Bits ι → ℝ)
    (m : ℕ) (B : ℝ) (layer : ∀ j,0<j → layerWeight p j y≤j*B) :
    expect p (fun b => (z b-expect p z)^2)≤
      m*(m+1:ℝ)*B+2*expect p (fun b => (z b-y b)^2)+
      (∑ i,expect p (fun b => (gradient p i z b)^2))/(m+1) := by
  let a := coefficient p z
  let f := coefficient p y
  let e := coefficient p (fun b => z b-y b)
  have w (k : ℕ) : (∑ A,if 0<A.card ∧ A.card≤k then (f A)^2 else 0)≤k*(k+1:ℝ)/2*B := by
    induction k with
    | zero =>
      have no (A : Finset ι) : ¬(0<A.card ∧ A.card≤0) := by omega
      simp only [no,ite_false,sum_const_zero,Nat.cast_zero,zero_mul,zero_div,le_refl]
    | succ k ih =>
      have eq (A : Finset ι) : (if 0<A.card ∧ A.card≤k+1 then (f A)^2 else 0)=
        (if 0<A.card ∧ A.card≤k then (f A)^2 else 0)+(layerCoefficients p (k+1) y A)^2 := by
        by_cases a : A.card=k+1
        · simp [a,layerCoefficients,f]
        · have iff : (0<A.card ∧ A.card≤k+1) ↔ (0<A.card ∧ A.card≤k) := by omega
          simp only [iff,layerCoefficients,if_neg a,zero_pow (by decide : 2≠0),add_zero]
      simp_rw [eq,sum_add_distrib]
      have h := layer (k+1) (by omega)
      change _+layerWeight p (k+1) y≤_
      push_cast at h ⊢; nlinarith only [ih,h]
  have pos : 0<(m:ℝ)+1 := by positivity
  let low (A : Finset ι) := if 0<A.card ∧ A.card≤m then (f A)^2 else 0
  have point (A : Finset ι) : (if A=∅ then 0 else (a A)^2)≤
      2*low A+2*(e A)^2+(A.card:ℝ)*(a A)^2/(m+1) := by
    have all : 0≤(A.card:ℝ)*(a A)^2/(m+1) := by positivity
    by_cases n : A=∅
    · subst A; simp [low,sq_nonneg]
    have npos := card_pos.mpr (nonempty_iff_ne_empty.mpr n)
    rw [if_neg n]
    by_cases km : A.card≤m
    · have del : e A=a A-f A := coefficient_subtract p z y A
      have ok : 0<A.card ∧ A.card≤m := ⟨npos,km⟩
      simp only [low,if_pos ok,del]
      nlinarith only [sq_nonneg (a A-2*f A),all]
    · have scale : (m:ℝ)+1≤A.card := by exact_mod_cast Nat.lt_of_not_ge km
      have up : (a A)^2≤(A.card:ℝ)*(a A)^2/(m+1) := (le_div_iff₀ pos).mpr (by
        simpa [mul_comm] using mul_le_mul_of_nonneg_right scale (sq_nonneg (a A)))
      simp [low,km]; nlinarith only [up,sq_nonneg (e A)]
  rw [variance_fourier p hp z,spectral_energy p hp z,parseval p hp (fun b => z b-y b)]
  have bound := sum_le_sum (s:=univ) (fun A _ => point A)
  simp only [sum_add_distrib,←mul_sum,←sum_div] at bound
  change _≤(m:ℝ)*(m+1)*B+2*(∑ A,e A^2)+(∑ A,(A.card:ℝ)*(a A)^2)/(m+1)
  have lo : (∑ A,low A)≤m*(m+1:ℝ)/2*B := w m
  linarith only [bound,lo]

end GTAll.Revealment
