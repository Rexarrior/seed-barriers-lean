import GTAll.NormalizedEntry
import Mathlib.Tactic.Linarith

namespace GTAll.Quenched

/-- Inclusion-exclusion through three terms for any integer number of
    independent contacts, including zero; written without truncated
    natural subtraction. -/
theorem hit_polynomial {p : ℝ} (hp : 0≤p) (one : p≤1) (m : ℕ) :
    let x := (m:ℝ)
    let hit := 1-(1-p)^m
    hit ≤ x*p ∧ x*p-x*(x-1)*p^2/2 ≤ hit ∧
      hit ≤ x*p-x*(x-1)*p^2/2+x*(x-1)*(x-2)*p^3/6 := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨first,second,third⟩ := ih
    dsimp only at first second third ⊢
    push_cast
    let x : ℝ := m
    have rest := pow_nonneg (sub_nonneg.mpr one) m
    have e0 : 0≤(1-(1-p)^m)*p := mul_nonneg (sub_nonneg.mpr
      (pow_le_one₀ (sub_nonneg.mpr one) (by linarith))) hp
    have e1 := mul_le_mul_of_nonneg_right first hp
    have e2 := mul_le_mul_of_nonneg_right second hp
    rw [pow_succ]
    constructor
    · nlinarith only [first,e0]
    constructor
    · nlinarith only [second,e1]
    · nlinarith only [third,e2]

open Finset
variable {C : Type*} [Fintype C]

/-- Exact finite all-unseeded component-mean error in (qc-profile);
    the quadratic term retains z cubed rather than the falling factorial. -/
theorem unseeded_mean_error (z : C → ℕ) (h H : ℕ) (rank : h≤H) {p : ℝ} (hp : 0≤p) (one : p≤1) :
    let S (k : ℕ) := ∑ c : C,(z c:ℝ)^k
    let mean := ∑ c : C,(z c:ℝ)*(1-(1-p)^(h*z c))
    |mean-p*h*S 2+(p*h)^2*S 3/2| ≤ p^2*H*S 2/2+(p*H)^3*S 4/6 := by
  let term (c : C) := (z c:ℝ)*(1-(1-p)^(h*z c))-p*h*(z c:ℝ)^2+(p*h)^2*(z c:ℝ)^3/2
  have hr : (h:ℝ)≤H := by exact_mod_cast rank
  have each (c) : |term c|≤p^2*H*(z c:ℝ)^2/2+(p*H)^3*(z c:ℝ)^4/6 := by
    let m := h*z c
    let x : ℝ := m
    let Z : ℝ := z c
    have Z0 : 0≤Z := Nat.cast_nonneg _
    have eq : x=(h:ℝ)*Z := Nat.cast_mul _ _
    have nn : 0≤x := Nat.cast_nonneg _
    have third : x*(x-1)*(x-2)≤x^3 := by
      by_cases mz : m=0
      · simp [x,mz]
      · have one' : (1:ℝ)≤x := by dsimp only [x]; exact_mod_cast (Nat.one_le_iff_ne_zero.mpr mz)
        nlinarith [mul_nonneg nn (sub_nonneg.mpr one')]
    have hits := hit_polynomial hp one m
    obtain ⟨_,low,high⟩ := hits
    have pos := mul_le_mul_of_nonneg_left low Z0
    have bound := mul_le_mul_of_nonneg_left high Z0
    have denom : x*(x-1)*(x-2)*p^3/6 ≤ x^3*p^3/6 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right third (pow_nonneg hp _)) (by norm_num)
    have err3 := mul_le_mul_of_nonneg_left denom Z0
    have height := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr (sq_nonneg p)) (sq_nonneg Z)
    have height3 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hp (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left hr hp) 3) (pow_nonneg Z0 4)
    change |Z*(1-(1-p)^m)-p*h*Z^2+(p*h)^2*Z^3/2| ≤ _
    change Z*(x*p-x*(x-1)*p^2/2) ≤ _ at pos
    change _ ≤ Z*(x*p-x*(x-1)*p^2/2+x*(x-1)*(x-2)*p^3/6) at bound
    rw [eq] at pos bound err3
    rw [abs_of_nonneg (by nlinarith only [pos,mul_nonneg (mul_nonneg (sq_nonneg p) (Nat.cast_nonneg h)) (sq_nonneg Z)])]
    nlinarith only [bound,err3,height,height3]
  have linear : (∑ c : C,term c) = (∑ c : C,(z c:ℝ)*(1-(1-p)^(h*z c)))-
      p*h*(∑ c : C,(z c:ℝ)^2)+(p*h)^2*(∑ c : C,(z c:ℝ)^3)/2 := by
    simp [term,mul_sum,sum_sub_distrib,sum_add_distrib,Finset.sum_div]
  dsimp only
  rw [←linear]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun c _ => each c)).trans_eq
  simp [sum_add_distrib,Finset.sum_div,mul_sum]

end GTAll.Quenched
