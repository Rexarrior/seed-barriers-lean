import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace GTAll

noncomputable def gridValue (n t Q : ℝ) := (t-n*Q)/(1-Q)
noncomputable def barrier (F : ℝ → ℝ) (z : ℝ) := (z-F z)/(1-F z)
noncomputable def drift (F : ℝ → ℝ) (a z : ℝ) := a+(1-a)*F z-z
noncomputable def slopeNumerator (F : ℝ → ℝ) (z : ℝ) := 1-F z-(1-z)*deriv F z

theorem meanQueue_seed (n a t Q : ℝ) (h : Q ≠ 1) :
    a + (n-a)*Q - t = (1-Q)*(a-gridValue n t Q) := by
  unfold gridValue
  field_simp [sub_ne_zero.mpr (Ne.symm h)]; ring

theorem grid_sign (n a t Q : ℝ) (h : Q < 1) :
    0 ≤ a+(n-a)*Q-t ↔ gridValue n t Q ≤ a := by
  rw [meanQueue_seed _ _ _ _ h.ne, mul_nonneg_iff_of_pos_left (sub_pos.mpr h), sub_nonneg]

theorem reference_variance (n a t Q : ℝ) (h : Q ≠ 1) :
    (n-a)*Q/(1-Q) =
      (t-gridValue n t Q+(gridValue n t Q-a)*Q)/(1-Q) := by
  unfold gridValue
  field_simp [sub_ne_zero.mpr (Ne.symm h)]; ring

theorem grid_increment (n t q e : ℝ) (h₀ : q ≠ 1) (h₁ : q+e ≠ 1) :
    gridValue n (t+1) (q+e) - gridValue n t q =
      (1-q-(n-t)*e)/((1-q)*(1-(q+e))) := by
  unfold gridValue
  field_simp [sub_ne_zero.mpr (Ne.symm h₀), sub_ne_zero.mpr (Ne.symm h₁)]; ring

theorem increment_slope (n t q e f : ℝ) :
    (1-(q+e)-(n-(t+1))*f) - (1-q-(n-t)*e) = -(n-t-1)*(f-e) := by ring

theorem compare_responses (z f q : ℝ) (hf : f ≠ 1) (hq : q ≠ 1) :
    gridValue 1 z q - gridValue 1 z f =
      -(1-z)*(q-f)/((1-q)*(1-f)) := by
  unfold gridValue
  field_simp [sub_ne_zero.mpr (Ne.symm hf), sub_ne_zero.mpr (Ne.symm hq)]; ring

theorem drift_factor (F : ℝ → ℝ) (a z : ℝ) (h : F z ≠ 1) :
    drift F a z = (1-F z)*(a-barrier F z) := by
  simpa [drift, barrier, gridValue] using meanQueue_seed 1 a z (F z) h

theorem barrier_derivative (F : ℝ → ℝ) (z : ℝ) (hf : DifferentiableAt ℝ F z)
    (h : F z ≠ 1) :
    HasDerivAt (barrier F) (slopeNumerator F z/(1-F z)^2) z := by
  have hh := ((hasDerivAt_id z).sub hf.hasDerivAt).div
    ((hasDerivAt_const z (1:ℝ)).sub hf.hasDerivAt) (sub_ne_zero.mpr (Ne.symm h))
  convert hh using 1; unfold slopeNumerator; simp [id]; ring

theorem slope_derivative (F : ℝ → ℝ) (z : ℝ) (hf : DifferentiableAt ℝ F z)
    (hf' : DifferentiableAt ℝ (deriv F) z) :
    HasDerivAt (slopeNumerator F) (-(1-z)*deriv (deriv F) z) z := by
  have hc := hasDerivAt_const z (1:ℝ)
  have hh := (hc.sub hf.hasDerivAt).sub (((hc.sub (hasDerivAt_id z))).mul hf'.hasDerivAt)
  convert hh using 1; simp [id]; ring

theorem max_barrier_iff {ι : Type*} [Fintype ι] [Nonempty ι] (n a : ℝ)
    (t Q : ι → ℝ) (hq : ∀ i, Q i < 1) :
    (∀ i, 0 ≤ a+(n-a)*Q i-t i) ↔
      Finset.univ.sup' Finset.univ_nonempty (fun i => gridValue n (t i) (Q i)) ≤ a := by
  simp [Finset.sup'_le_iff, grid_sign _ _ _ _ (hq _)]

theorem quadratic_loss (b k δ : ℝ) (hk : k ≠ 0) :
    b*(b/k+δ)-k*(b/k+δ)^2/2 = b^2/(2*k)-k*δ^2/2 := by field_simp; ring

theorem displaced_cubic (k j z δ : ℝ) (hk : k ≠ 0) :
    -k*δ^2/2-j*z^2*δ/2 = j^2*z^4/(8*k)-k*(δ+j*z^2/(2*k))^2/2 := by
  field_simp
  ring

theorem center_coefficients (c s r u d : ℝ) (hd : d ≠ 0) (hs : s ≠ 0) :
    let k := s*d^2
    let j := r*d^3
    let l := u*d^4
    let z := (c/d)/k
    let a := (c/d)^2/(2*k)
    a-j*z^3/6-l*z^4/24+j^2*z^4/(8*k)+a*z-a^2 =
      a-r*c^3/(6*s^3*d^6)+c^3/(2*s^2*d^7)+
        c^4/d^8*(-1/(4*s^2)+r^2/(8*s^5)-u/(24*s^4)) := by
  dsimp
  field_simp
  ring

theorem prescribed_deficit (d c v : ℝ) (hd : d ≠ 0) :
    1-((1-c/d)/d)*(d+v-1) = (c+1-v)/d + c*(v-1)/d^2 := by field_simp; ring

end GTAll
