import Mathlib.Analysis.Calculus.Taylor
import GTAll.Center

namespace GTAll.FixedOrder
open Set

/-- Full endpoint data on the manuscript's closed interval. The exponent is m = k+2. -/
structure Jet (k : ℕ) (L b f M : ℝ) (F : ℝ → ℝ) : Prop where
  length_pos : 0 < L
  smooth : ContDiffOn ℝ ((k+3 : ℕ) : WithTop ℕ∞) F (Icc 0 L)
  at_zero : F 0 = 0
  first : iteratedDerivWithin 1 F (Icc 0 L) 0 = 1-b
  vanish : ∀ j : ℕ, 2 ≤ j → j < k+2 → iteratedDerivWithin j F (Icc 0 L) 0 = 0
  leading : iteratedDerivWithin (k+2) F (Icc 0 L) 0 = f
  remainder : ∀ z ∈ Icc 0 L, |iteratedDerivWithin (k+3) F (Icc 0 L) z| ≤ M

variable {k : ℕ} {L b f M z : ℝ} {F : ℝ → ℝ}

private theorem derivative_shift (j n : ℕ) (u : ℝ) :
    iteratedDerivWithin n (iteratedDerivWithin j F (Icc 0 L)) (Icc 0 L) u =
    iteratedDerivWithin (n+j) F (Icc 0 L) u := by
  rw [iteratedDerivWithin_eq_iterate, iteratedDerivWithin_eq_iterate, Function.iterate_add_apply]
  exact congrArg (fun g => (fun a : ℝ → ℝ => derivWithin a (Icc 0 L))^[n] g u)
    (funext (fun _ => iteratedDerivWithin_eq_iterate))

private theorem jet_remainder (h : Jet k L b f M F) (j n : ℕ) (hj : n+j = k+2)
    (hz : z ∈ Icc 0 L) :
    |iteratedDerivWithin j F (Icc 0 L) z -
      ∑ i ∈ Finset.range (n+1), ((i.factorial : ℝ)⁻¹ * z^i) *
        iteratedDerivWithin (i+j) F (Icc 0 L) 0| ≤ M*z^(n+1)/n.factorial := by
  have hu := uniqueDiffOn_Icc h.length_pos
  have hd := (contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hu).mp h.smooth
  have hs : ContDiffOn ℝ ((n+1 : ℕ) : WithTop ℕ∞)
      (iteratedDerivWithin j F (Icc 0 L)) (Icc 0 L) := by
    apply (contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hu).mpr
    constructor
    · intro i hi
      simpa only [funext (derivative_shift (F := F) (L := L) j i)] using hd.1 (i+j) (by omega)
    · intro i hi
      simpa only [funext (derivative_shift (F := F) (L := L) j i)] using hd.2 (i+j) (by omega)
  have rem := taylor_mean_remainder_bound (n := n) h.length_pos.le hs hz (C := M) (by
    intro y hy
    rw [derivative_shift, show n+1+j = k+3 by omega, Real.norm_eq_abs]
    exact h.remainder y hy)
  simpa only [Real.norm_eq_abs, taylor_within_apply, sub_zero, smul_eq_mul, derivative_shift] using rem

theorem response_taylor (h : Jet k L b f M F) (hz : z ∈ Icc 0 L) :
    |F z - ((1-b)*z + f*z^(k+2)/(k+2).factorial)| ≤ M*z^(k+3)/(k+2).factorial := by
  have hr := jet_remainder h 0 (k+2) (by omega) hz
  simp only [Nat.add_zero, iteratedDerivWithin_zero, Finset.sum_range_succ (n := k+2),
    h.leading] at hr
  have low : (∑ i ∈ Finset.range (k+2), ((i.factorial : ℝ)⁻¹*z^i) *
      iteratedDerivWithin i F (Icc 0 L) 0) = (1-b)*z := by
    rw [Finset.sum_eq_single 1]
    · simp [h.first, mul_comm]
    · intro i hi hne
      by_cases hi0 : i=0
      · simp [hi0,h.at_zero]
      · rw [h.vanish i (by omega) (Finset.mem_range.mp hi), mul_zero]
    · simp
  rw [low] at hr
  convert hr using 3
  · ring

theorem first_taylor (h : Jet k L b f M F) (hz : z ∈ Icc 0 L) :
    |iteratedDerivWithin 1 F (Icc 0 L) z - ((1-b) + f*z^(k+1)/(k+1).factorial)| ≤
    M*z^(k+2)/(k+1).factorial := by
  have hr := jet_remainder h 1 (k+1) rfl hz
  rw [Finset.sum_range_succ, h.leading] at hr
  have low : (∑ i ∈ Finset.range (k+1), ((i.factorial : ℝ)⁻¹*z^i) *
      iteratedDerivWithin (i+1) F (Icc 0 L) 0) = 1-b := by
    rw [Finset.sum_eq_single 0]
    · simp [h.first]
    · intro i hi hne
      rw [h.vanish (i+1) (by omega) (by have := Finset.mem_range.mp hi; omega), mul_zero]
    · simp
  rw [low] at hr
  convert hr using 3
  · ring

theorem second_taylor (h : Jet k L b f M F) (hz : z ∈ Icc 0 L) :
    |iteratedDerivWithin 2 F (Icc 0 L) z - f*z^k/k.factorial| ≤
    M*z^(k+1)/k.factorial := by
  have hr := jet_remainder h 2 k rfl hz
  rw [Finset.sum_range_succ, h.leading, Finset.sum_eq_zero, zero_add] at hr
  · convert hr using 3
    ring
  · intro i hi
    rw [h.vanish (i+2) (by omega) (by have := Finset.mem_range.mp hi; omega), mul_zero]

theorem positive_second (h : Jet k L b f M F) (hz : z ∈ Icc 0 L) (hz' : 0 < z)
    (hsmall : M*z < f) : 0 < iteratedDerivWithin 2 F (Icc 0 L) z := by
  have hr := (abs_le.mp (second_taylor h hz)).1
  have hf : (0:ℝ) < k.factorial := by positivity
  have he : M*z^(k+1)/k.factorial < f*z^k/k.factorial := by
    apply div_lt_div_of_pos_right _ hf
    rw [pow_succ]
    nlinarith only [mul_lt_mul_of_pos_right hsmall (pow_pos hz' k)]
  linarith

end GTAll.FixedOrder
