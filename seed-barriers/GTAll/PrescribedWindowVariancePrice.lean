import GTAll.PrescribedWindowCubicMass
import GTAll.ReferenceVariance

namespace GTAll.Prescribed
open Finset GTAll.Quenched

/-- Pointwise variance loss for the event that a threshold-one vertex
receives its first clock hit, including the actual threshold-one mass. -/
theorem typed_ordinary_variance_loss {q z : ℝ} (qn : 0≤q) (q1 : q≤1) (zn : 0≤z) (z1 : z≤1) (j : ℕ) :
    let p := q*(1-(1-z)^j)
    0≤q*j*z-p*(1-p) ∧ q*j*z-p*(1-p)≤(3/2)*q*((j:ℝ)*z)^2 := by
  let h := 1-(1-z)^j
  have nn : 0≤h := sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr z1) (sub_le_self _ zn))
  have u : h≤j*z := (hit_polynomial zn z1 j).1
  have l := (hit_polynomial zn z1 j).2.1
  have qh := mul_nonneg qn nn
  have qu := mul_le_mul_of_nonneg_left u qn
  have square := pow_le_pow_left₀ nn u 2
  have bounded : q*q≤q := mul_le_of_le_one_right qn q1
  have extra := mul_le_mul_of_nonneg_right bounded (sq_nonneg h)
  change 0≤q*j*z-q*h*(1-q*h) ∧ q*j*z-q*h*(1-q*h)≤_
  constructor
  · nlinarith only [qu,sq_nonneg (q*h)]
  · change q*j*z-q*h*(1-q*h)≤(3/2)*q*((j:ℝ)*z)^2
    change (j:ℝ)*z-(j:ℝ)*((j:ℝ)-1)*z^2/2≤h at l
    have loss : q*j*z-q*h ≤ q*((j:ℝ)*z)^2/2 := by
      nlinarith only [mul_le_mul_of_nonneg_left l qn,mul_nonneg (mul_nonneg qn (Nat.cast_nonneg j)) (sq_nonneg z)]
    have quad : (q*h)^2≤q*((j:ℝ)*z)^2 := by
      calc (q*h)^2 = q*q*h^2 := by ring
           _ ≤ q*h^2 := extra
           _ ≤ _ := mul_le_mul_of_nonneg_left square qn
    calc q*(j:ℝ)*z-q*h*(1-q*h) = q*j*z-q*h+(q*h)^2 := by ring
         _ ≤ _ := add_le_add loss quad
         _ = _ := by ring

/-- Absolute error between the leading all-label cubic mass and the
actual variance after omitting any fixed seed identities. -/
theorem prescribed_rank_variance_price {I : Type*} [Fintype I] [DecidableEq I]
    (j : I → ℕ) (S : Finset I) {q z D : ℝ} (qn : 0≤q) (q1 : q≤1) (zn : 0≤z) (z1 : z≤1)
    (maxdeg : ∀ i,(j i:ℝ)≤D) :
    let p i := q*(1-(1-z)^(j i))
    let V := ∑ i∈univ \ S,(j i:ℝ)^2*p i*(1-p i)
    let M := q*z*∑ i,(j i:ℝ)^3
    0≤M-V ∧ M-V≤q*z*S.card*D^3+(3/2)*D*z*M := by
  classical
  intro p V M
  let A i := q*z*(j i:ℝ)^3
  let B i := (j i:ℝ)^2*p i*(1-p i)
  have eq : M-V=(∑ i∈S,A i)+∑ i∈univ \ S,(A i-B i) := by
    have split := sum_sdiff (s₁:=S) (s₂:=univ) (f:=A) (subset_univ _)
    dsimp only [M,V,A,B]; rw [mul_sum,sum_sub_distrib]
    dsimp only [A] at split
    linarith only [split]
  have bound i : 0≤A i-B i ∧ A i-B i≤(3/2)*D*z*A i := by
    obtain ⟨lo,hi⟩ := typed_ordinary_variance_loss qn q1 zn z1 (j i)
    have nn : 0≤(j i:ℝ) := Nat.cast_nonneg _
    have l := mul_nonneg (sq_nonneg (j i:ℝ)) lo
    have u := mul_le_mul_of_nonneg_left hi (sq_nonneg (j i:ℝ))
    have mx := mul_le_mul_of_nonneg_right (maxdeg i) (by positivity : 0≤(3/2:ℝ)*q*z^2*(j i:ℝ)^3)
    dsimp only [A,B,p]
    constructor <;> nlinarith only [l,u,mx]
  have non i : 0≤A i := by dsimp only [A]; positivity
  rw [eq]
  constructor
  · exact add_nonneg (sum_nonneg fun i _ => non i) (sum_nonneg fun i _ => (bound i).1)
  · apply add_le_add
    · have point i : A i≤q*z*D^3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (maxdeg i) 3) (mul_nonneg qn zn)
      exact (sum_le_sum (fun i _ => point i)).trans_eq (by simp; ring)
    · apply (sum_le_sum (fun i _ => (bound i).2)).trans
      rw [←mul_sum]
      by_cases em : Nonempty I
      · obtain ⟨i⟩ := em
        have dn := (Nat.cast_nonneg (j i) (α:=ℝ)).trans (maxdeg i)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        dsimp only [M]; rw [mul_sum]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => non i)
      · letI := not_nonempty_iff.mp em
        simp [M]

end GTAll.Prescribed
