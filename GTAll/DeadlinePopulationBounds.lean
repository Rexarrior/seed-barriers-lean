import GTAll.DeadlineWordTails
import Mathlib.Data.Nat.Choose.Bounds

namespace GTAll.Quenched

/-- Finite variance and third-order witness budgets from the actual column
third power sum, rank cutoff and population sizes under p=d/n. -/
theorem deadline_population_bounds {n d f S₃ D₂ D₃ H G C : ℝ} (R : ℕ) (np : 0<n) (dp : 0<d)
    (f₀ : 0≤f) (s₀ : 0≤S₃) (_c₀ : 0≤C) (N₂ : 0≤D₂) (N₃ : 0≤D₃)
    (fmax : f≤H*n/d^4) (sum : S₃≤G*n*d^2) (cut : (R:ℝ)≤C*n/d^3)
    (two : D₂≤n) (three : D₃≤n) :
    (d/n)*f*S₃≤(H*G)*n/d ∧
    D₂*(R.choose 2:ℝ)*(d/n)^2≤C^2*n/d^4 ∧
    D₃*(R.choose 3:ℝ)*(d/n)^3≤C^3*n/d^6 := by
  have pn := div_nonneg dp.le np.le
  have cap : (R:ℝ)*(d/n)≤C/d^2 := (mul_le_mul_of_nonneg_right cut pn).trans_eq (by field_simp; ring)
  have row (j : ℕ) {L : ℝ} (Ln : 0≤L) (le : L≤n) :
      L*(R.choose j:ℝ)*(d/n)^j≤n*(C/d^2)^j := by
    have choose : (R.choose j:ℝ)≤(R:ℝ)^j := by exact_mod_cast Nat.choose_le_pow R j
    calc
      _ ≤ L*(R:ℝ)^j*(d/n)^j := by gcongr
      _ = L*((R:ℝ)*(d/n))^j := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul le (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) pn) cap j) (by positivity) np.le
  constructor
  · apply (mul_le_mul (mul_le_mul_of_nonneg_left fmax pn) sum s₀ (mul_nonneg pn (f₀.trans fmax))).trans_eq
    field_simp; ring
  · exact ⟨(row 2 N₂ two).trans_eq (by ring),(row 3 N₃ three).trans_eq (by ring)⟩

/-- Binomial replacement and losses of threshold-two seed rows in the
short-rank quadratic approximation. Constants keep track of all three orders. -/
theorem deadline_replacement_scales {n d R M N C K : ℝ} (np : 0<n) (dp : 0<d)
    (rn : 0≤R) (_nn : 0≤N) (mn : N≤M) (size : N≤n) (cut : R≤C*n/d^3)
    (seeds : M-N≤K*n/d^4) :
    N*(((d/n)*R)^3/3+(d/n)^2*R/2)+(M-N)*(d/n)^2*R^2/2≤
      C^3*n/(3*d^6)+C/(2*d)+K*C^2*n/(2*d^8) := by
  have pp := div_nonneg dp.le np.le
  have cap : d/n*R≤C/d^2 := (mul_le_mul_of_nonneg_left cut pp).trans_eq (by field_simp; ring)
  have rpc : 0≤d/n*R := mul_nonneg pp rn
  have α := mul_le_mul size (pow_le_pow_left₀ rpc cap 3) (pow_nonneg rpc _) np.le
  have β := mul_le_mul size (mul_le_mul_of_nonneg_left cap pp) (mul_nonneg pp rpc) np.le
  have γ := mul_le_mul seeds (pow_le_pow_left₀ rpc cap 2) (sq_nonneg _) ((sub_nonneg.mpr mn).trans seeds)
  have pc : n*(C/d^2)^3=C^3*n/d^6 := by ring
  have qc : n*(d/n*(C/d^2))=C/d := by field_simp; ring
  have rc : (K*n/d^4)*(C/d^2)^2=K*C^2*n/d^8 := by ring
  rw [pc] at α; rw [qc] at β; rw [rc] at γ
  rw [show C^3*n/(3*d^6)=(C^3*n/d^6)/3 by ring,show C/(2*d)=(C/d)/2 by ring,
    show K*C^2*n/(2*d^8)=(K*C^2*n/d^8)/2 by ring]
  nlinarith only [α,β,γ]

end GTAll.Quenched
