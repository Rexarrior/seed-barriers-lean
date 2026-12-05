import GTAll.ReferenceUnseededVarianceLimit
import GTAll.ReferenceMissingCubic

namespace GTAll.Quenched
open Finset MeasureTheory

/-- An error estimate for the total reference variance using the actual
fourth component mass. The missing seeded components are separate, and
no uniform bound on the maximum component contact probability is needed. -/
theorem reference_variance_fourth_price {C : Type*} [Fintype C] [DecidableEq C]
    (z : C → ℕ) (S : Finset C) (h : ℕ) {p : ℝ} (pn : 0≤p) (p1 : p≤1) (a : ℝ) :
    let s j := (1-p)^(h*z j)
    let V := a^2*∑ j∈univ \ S,(z j:ℝ)^2*s j*(1-s j)
    let T := a^2*(p*h)*(∑ j,(z j:ℝ)^3)
    0≤T-V ∧ T-V≤a^2*(p*h)*(∑ j∈S,(z j:ℝ)^3)+(3/2)*a^2*(p*h)^2*(∑ j,(z j:ℝ)^4) := by
  intro s V T
  let U := univ \ S
  let e (j : C) := a^2*((p*h)*(z j:ℝ)^3-(z j:ℝ)^2*s j*(1-s j))
  let K := (3/2:ℝ)*a^2*(p*h)^2
  have kn : 0≤K := by dsimp [K]; positivity
  have price (j : C) : 0≤e j ∧ e j≤K*(z j:ℝ)^4 := by
    have ⟨lo,hi⟩ := column_hit_variance_error pn p1 (h*z j)
    simp only [Nat.cast_mul] at lo hi
    have zn := sq_nonneg (z j:ℝ)
    have coef := mul_nonneg (sq_nonneg a) zn
    dsimp only [e,K,s]
    constructor
    · nlinarith only [mul_nonneg coef lo]
    · nlinarith only [mul_le_mul_of_nonneg_left hi coef]
  have group : (∑ j∈U,(z j:ℝ)^3)+(∑ j∈S,(z j:ℝ)^3)=∑ j,(z j:ℝ)^3 := sum_sdiff (subset_univ _)
  have decomp : T-V=a^2*(p*h)*(∑ j∈S,(z j:ℝ)^3)+(∑ j∈U,e j) := by
    dsimp only [T,V,e]
    rw [←group,←mul_sum,sum_sub_distrib,←mul_sum]
    dsimp only [U]; ring
  have restricted := sum_le_sum (s:=U) (fun j _ => (price j).2)
  have enlarged : (∑ j∈U,(z j:ℝ)^4)≤∑ j,(z j:ℝ)^4 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
  rw [decomp]
  have sumK : (∑ j∈U,K*(z j:ℝ)^4)=K*(∑ j∈U,(z j:ℝ)^4) := (mul_sum _ _ _).symm
  rw [sumK] at restricted
  exact ⟨add_nonneg (by positivity) (sum_nonneg fun j _ => (price j).1),
    add_le_add_left (restricted.trans (mul_le_mul_of_nonneg_left enlarged kn)) _⟩

/-- Sum of absolute centered third moments for the exact Bernoulli component
hit factors. The factor p*h multiplies the fourth component mass. -/
theorem reference_bernoulli_third_price {C : Type*} [Fintype C] [DecidableEq C]
    (z : C → ℕ) (S : Finset C) (h : ℕ) {p : ℝ} (pn : 0≤p) (p1 : p≤1) (a : ℝ) :
    let q j := 1-(1-p)^(h*z j)
    (∑ j∈univ \ S,|a*(z j:ℝ)|^3*((1-q j)*(q j)^3+q j*(1-q j)^3)) ≤
      2*|a|^3*(p*h)*(∑ j,(z j:ℝ)^4) := by
  intro q
  let U := univ \ S
  have row (j : C) : |a*(z j:ℝ)|^3*((1-q j)*(q j)^3+q j*(1-q j)^3) ≤
      (2*|a|^3*(p*h))*(z j:ℝ)^4 := by
    have qn : 0≤q j := sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr p1) (sub_le_self _ pn))
    have q1 : q j≤1 := sub_le_self _ (pow_nonneg (sub_nonneg.mpr p1) _)
    have raw := (hit_polynomial pn p1 (h*z j)).1
    simp only [Nat.cast_mul] at raw
    change q j≤_ at raw
    have cube : (q j)^3≤q j := by calc
      (q j)^3 = q j*(q j)^2 := by ring
      _ ≤ q j := mul_le_of_le_one_right qn (pow_le_one₀ qn q1)
    have left := mul_le_of_le_one_left (pow_nonneg qn 3) (show 1-q j≤1 by linarith)
    have right := mul_le_of_le_one_right qn (pow_le_one₀ (sub_nonneg.mpr q1) (sub_le_self _ qn) (n:=3))
    have total : (1-q j)*(q j)^3+q j*(1-q j)^3≤2*((h:ℝ)*(z j:ℝ)*p) := by linarith only [left,cube,right,raw]
    have bnd := mul_le_mul_of_nonneg_left total (pow_nonneg (abs_nonneg (a*(z j:ℝ))) 3)
    apply bnd.trans_eq
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (z j) : 0≤(z j:ℝ))]; ring
  have sum := sum_le_sum (s:=U) (fun j _ => row j)
  rw [←mul_sum] at sum
  exact sum.trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)) (by positivity))

end GTAll.Quenched
