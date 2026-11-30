import GTAll.RestrictedFourier

namespace GTAll.Revealment

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem expect_mono (p : ι → ℝ) (hp : ∀ i,0<p i ∧ p i<1) {f g : Bits ι → ℝ}
    (h : ∀ b,f b≤g b) : expect p f≤expect p g :=
  sum_le_sum (fun b _ => mul_le_mul_of_nonneg_left (h b) (mass_nonnegative p hp b))

/-- Deterministic tree with private input held fixed. The layer is charged
    separately to each Fourier support it touches, before averaging the private input. -/
theorem tree_layer {j : ℕ} (hj : 0<j) (p : ι → ℝ) (hp : ∀ i,0<p i ∧ p i<1)
    (a : Finset ι → ℝ) (hom : ∀ B,B.card≠j → a B=0) {α : Type*} (T : Tree ι α) :
    let g := synthesis p a
    let J := fun b => (T.run b).1
    expect p (fun b => (expect p (fun x => g (splice (J b) b x)))^2) ≤
      ∑ A,a A^2*expect p (fun b => if Disjoint A (J b) then 0 else 1) := by
  let g := synthesis p a
  let J := fun b => (T.run b).1
  let r := fun b x => g (splice (J b) b x)
  have point (b : Bits ι) : (expect p (r b))^2+
      (∑ A,if Disjoint A (J b) then a A^2 else 0)≤expect p (fun x => (r b x)^2) := by
    let f (A : Finset ι) := if Disjoint A (J b) then a A^2 else 0
    have h0 : a ∅=0 := hom ∅ (by simpa using hj.ne)
    have empty : coefficient p (r b) ∅=expect p (r b) := by simp [coefficient,character]
    have bd (A : Finset ι) (ne : A≠∅) : f A≤(coefficient p (r b) A)^2 := by
      by_cases deg : A.card=j
      · have eq := surviving p hp a hom (J b) A b deg
        change coefficient p (r b) A=_ at eq
        rw [eq]; dsimp [f]; split_ifs <;> simp
      · dsimp [f]; rw [hom A deg]; simp [sq_nonneg]
    rw [parseval p hp (r b)]
    change _+∑ A,f A≤_
    rw [← add_sum_erase univ f (mem_univ (∅ : Finset ι)),← add_sum_erase univ
      (fun A => (coefficient p (r b) A)^2) (mem_univ ∅),empty]
    have z : f ∅=0 := by simp [f,h0]
    rw [z,zero_add]; exact add_le_add_left (sum_le_sum (fun A h => bd A (mem_erase.mp h).1)) _
  have averaged := expect_mono p hp point
  have norm := resample T p (fun x => (g x)^2) (fun _ => 1)
  simp only [one_mul,expectation_one p hp,mul_one] at norm
  have total : expect p (fun b => expect p (fun x => (r b x)^2))=∑ A,a A^2 := by
    rw [show expect p (fun b => expect p (fun x => (r b x)^2))=_ from norm]
    simpa only [sq] using parseval_pair p hp a a
  have charge (A : Finset ι) :
      expect p (fun b => if Disjoint A (J b) then (a A)^2 else 0)+
        (a A)^2*expect p (fun b => if Disjoint A (J b) then 0 else 1)=(a A)^2 := by
    have unit := expectation_one p hp
    change (∑ b,mass p b*1)=1 at unit
    simp only [mul_one] at unit
    calc
      _ = ∑ b,mass p b*(a A)^2 := by
        simp only [expect,mul_sum,←sum_add_distrib]
        apply sum_congr rfl; intro b _; by_cases h : Disjoint A (J b) <;> simp [h,mul_comm]
      _ = _ := by rw [← sum_mul,unit,one_mul]
  have totalCharge := congrArg (fun t : Finset ι → ℝ => ∑ A,t A) (funext charge)
  simp only [sum_add_distrib] at totalCharge
  change expect p (fun b => (expect p (r b))^2+∑ A,if Disjoint A (J b) then a A^2 else 0)≤
    expect p (fun b => expect p (fun x => (r b x)^2)) at averaged
  rw [total] at averaged
  simp only [expect,mul_add,sum_add_distrib,mul_sum] at averaged
  rw [sum_comm (s:=univ (α:=Bits ι)) (t:=univ (α:=Finset ι))] at averaged
  change expect p (fun b => (expect p (r b))^2)≤_
  dsimp only [expect] at totalCharge ⊢
  linarith only [averaged,totalCharge]

end GTAll.Revealment
