import GTAll.DecisionTree

namespace GTAll.Revealment

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem expectation_one (p : ι → ℝ) (hp : ∀ i,0<p i ∧ p i<1) :
    expect p (fun _ => 1)=1 := by
  have eq := orthogonality p hp (∅ : Finset ι) ∅
  simpa [character] using eq

omit [DecidableEq ι] in
theorem mass_nonnegative (p : ι → ℝ) (hp : ∀ i,0<p i ∧ p i<1) (x : Bits ι) : 0≤mass p x := by
  apply prod_nonneg; intro i _
  cases e : x i <;> simp [weight,(hp i).1.le,sub_nonneg.mpr (hp i).2.le]

theorem parseval (p : ι → ℝ) (hp : ∀ i,0<p i ∧ p i<1) (g : Bits ι → ℝ) :
    expect p (fun x => (g x)^2)=∑ A,(coefficient p g A)^2 := by
  simpa only [fourier_inversion p hp,sq] using parseval_pair p hp (coefficient p g) (coefficient p g)

theorem restriction_character (p : ι → ℝ) (B J : Finset ι) (b x : Bits ι) :
    character p B (splice J b x)=character p (B∩J) b*character p (B\J) x := by
  simp only [character,←prod_mul_distrib]
  apply prod_congr rfl; intro i _
  by_cases a : i∈B <;> by_cases j : i∈J <;> simp [splice,a,j]

theorem surviving {j : ℕ} (p : ι → ℝ) (hp : ∀ i,0<p i ∧ p i<1)
    (a : Finset ι → ℝ) (homogeneous : ∀ B,B.card≠j → a B=0)
    (J A : Finset ι) (b : Bits ι) (degree : A.card=j) :
    coefficient p (fun x => synthesis p a (splice J b x)) A=if Disjoint A J then a A else 0 := by
  have flat (B : Finset ι) (hd : B.card=j) :
      B\J=A ↔ B=A ∧ Disjoint A J := by
    constructor
    · intro eq
      have sub : A⊆B := eq ▸ sdiff_subset
      have same := eq_of_subset_of_card_le sub (by omega)
      refine ⟨same.symm,?_⟩
      rw [← eq]; exact disjoint_sdiff.symm
    · rintro ⟨rfl,dis⟩; exact sdiff_eq_self_iff_disjoint.mpr dis
  have expand : coefficient p (fun x => synthesis p a (splice J b x)) A=
    ∑ B,a B*character p (B∩J) b*expect p (fun x => character p (B\J) x*character p A x) := by
    simp only [coefficient,expect,synthesis,restriction_character,mul_sum,sum_mul]
    rw [sum_comm (s:=univ (α:=Bits ι)) (t:=univ (α:=Finset ι))]
    apply sum_congr rfl; intro B _; apply sum_congr rfl; intro x _; ring
  rw [expand]
  simp_rw [orthogonality p hp]
  have term (B : Finset ι) : a B*character p (B∩J) b*(if B\J=A then 1 else 0)=
      if B=A ∧ Disjoint A J then a A else 0 := by
    by_cases dj : B.card=j
    · by_cases e : B\J=A
      · obtain ⟨eq,dis⟩ := (flat B dj).mp e
        simp [e,eq,dis,disjoint_iff_inter_eq_empty.mp dis,character]
      · have n : ¬(B=A ∧ Disjoint A J) := fun h => e ((flat B dj).mpr h)
        rw [if_neg e,if_neg n,mul_zero]
    · have ne : B≠A := fun e => dj (e ▸ degree)
      simp [homogeneous B dj,ne]
  simp_rw [term]
  by_cases d : Disjoint A J <;> simp [d]

end GTAll.Revealment
