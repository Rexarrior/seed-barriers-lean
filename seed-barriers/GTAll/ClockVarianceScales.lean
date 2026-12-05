import GTAll.ClockTileTimes
import GTAll.QueueConcentration

namespace GTAll.ClockMargins
open Finset MeasureTheory GTAll.Clocks
set_option autoImplicit false
variable {I : Type*} [Fintype I]

theorem vertex_budget (degree : I → ℕ) (ν : I → Measure ℕ) {d C z : ℝ} (d1 : 1≤d) (Cp : 0≤C)
    (zp : 0≤z) (cap : ∀ i,(degree i:ℝ)≤2*d) (one : ∀ i,(ν i).real {1}≤C/d) :
    varianceBudget degree ν (2*d) z≤Fintype.card I*((8*C+2)*d^2*z+8*d^4*z^2) := by
  have dp : 0<d := by linarith
  apply (min_le_right _ _).trans
  convert sum_le_sum (s:=univ) (g:=fun _ => (8*C+2)*d^2*z+8*d^4*z^2) (fun i _ => ?_) using 1
  · simp; ring
  · have c₃ := pow_le_pow_left₀ (Nat.cast_nonneg _) (cap i) 3
    have c₄ := pow_le_pow_left₀ (Nat.cast_nonneg _) (cap i) 4
    have mass := mul_le_mul (one i) c₃ (pow_nonneg (Nat.cast_nonneg (α:=ℝ) (degree i)) 3) (div_nonneg Cp dp.le)
    have d2 : d≤d^2 := by nlinarith only [mul_nonneg dp.le (sub_nonneg.mpr d1)]
    have q : C/d*(2*d)^3=8*C*d^2 := by field_simp; ring
    rw [q] at mass
    dsimp [varianceTerm]; nlinarith only [mul_le_mul_of_nonneg_right mass zp,
      mul_le_mul_of_nonneg_right (cap i) zp,mul_le_mul_of_nonneg_right c₄ (sq_nonneg z),mul_le_mul_of_nonneg_right d2 zp]

theorem seed_table {A n d : ℝ} (d1 : 1≤d)
    (a : ℕ) (size : (a:ℝ)≤A*n/d^4) :
    2*(a:ℝ)*(2*d)^2≤8*A*n/d^2 := by
  have dp : 0<d := by linarith
  calc
    _=(a:ℝ)*(2*(2*d)^2) := by ring
    _≤(A*n/d^4)*(2*(2*d)^2) := mul_le_mul_of_nonneg_right size (by positivity)
    _=_ := by field_simp; ring

theorem middle_grid (K ρ L n d s : ℝ) (kp : 0<K) (rp : 0<ρ) (lp : 0<L) (np : 0<n)
    (dp : 0<d) (s0 : L/d^3≤s) {l r : ℝ} (ordered : l≤r) (length : r-l≤K*s) :
    ((⌈4*(r-l)*(n*(2*d)^2)/(ρ*n*d^3*s^2)⌉₊+1:ℕ):ℝ)≤2+16*K/(ρ*L)*d^2 := by
  have sp := (div_pos lp (pow_pos dp 3)).trans_le s0
  have length0 := sub_nonneg.mpr ordered
  have h := Nat.ceil_lt_add_one (show 0≤4*(r-l)*(n*(2*d)^2)/(ρ*n*d^3*s^2) by positivity)
  have m := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right length (by positivity : 0≤4*(n*(2*d)^2)))
    (show 0≤ρ*n*d^3*s^2 by positivity)
  have main : 4*(r-l)*(n*(2*d)^2)/(ρ*n*d^3*s^2)≤16*K/(ρ*d*s) := by
    convert m using 1 <;> field_simp <;> ring
  have x := (div_le_iff₀ (pow_pos dp 3)).mp s0
  have ratio : 16*K/(ρ*d*s)≤16*K/(ρ*L)*d^2 := by
    calc
      _=16*K*d^2/(ρ*(s*d^3)) := by field_simp; ring
      _≤16*K*d^2/(ρ*L) := div_le_div_of_nonneg_left (by positivity) (mul_pos rp lp) (mul_le_mul_of_nonneg_left x rp.le)
      _=_ := by ring
  push_cast; linarith

end GTAll.ClockMargins
