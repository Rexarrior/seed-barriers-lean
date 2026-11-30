import GTAll.DeadlineUniformGrowth
import Mathlib.Data.Nat.Choose.Bounds

namespace GTAll.Quenched
open Real

/-- Rounding the printed mass cap and service cap, allowing any real
stationary retained mass (including a nonpositive value). -/
theorem revealment_rounded_caps {n d q qmin c K₀ ℓ ρ : ℝ}
    (np : 0<n) (dp : 0<d) (qp : 0<qmin) (hq : qmin≤q)
    (cn : 0≤c) (kn : 0≤K₀) (lg : 2≤ℓ) :
    (⌊(1-4/ℓ^2)*min ρ (c*n/(q*d^3))⌋₊ : ℝ) ≤ (c/qmin)*n/d^3 ∧
    (⌈K₀*n/(q*d^4)⌉₊ : ℝ) ≤ (K₀/qmin)*n/d^4+1 := by
  have qpos := qp.trans_le hq
  have den : 4≤ℓ^2 := by nlinarith only [lg,sq_nonneg (ℓ-2)]
  have lp : 0<ℓ^2 := by linarith only [den]
  have mult : 0≤1-4/ℓ^2 := sub_nonneg.mpr ((div_le_one lp).mpr den)
  have small : 1-4/ℓ^2≤1 := sub_le_self _ (by positivity)
  have divcomp (x : ℝ) (xn : 0≤x) (k : ℕ) :
      x*n/(q*d^k) ≤ (x/qmin)*n/d^k := by
    rw [show (x/qmin)*n/d^k=x*n/(qmin*d^k) by ring]
    exact div_le_div_of_nonneg_left (mul_nonneg xn np.le) (by positivity)
      (mul_le_mul_of_nonneg_right hq (by positivity))
  have cap := (mul_le_mul_of_nonneg_left (min_le_right ρ (c*n/(q*d^3))) mult).trans
    ((mul_le_mul_of_nonneg_right small (show 0≤c*n/(q*d^3) by positivity)).trans_eq (one_mul _))
  have rounded : (⌊(1-4/ℓ^2)*min ρ (c*n/(q*d^3))⌋₊ : ℝ)≤(⌊(c/qmin)*n/d^3⌋₊ : ℝ) := by
    exact_mod_cast Nat.floor_mono (cap.trans (divcomp c cn 3))
  exact ⟨rounded.trans
      (Nat.floor_le (show 0≤(c/qmin)*n/d^3 by positivity)),
    (Nat.ceil_lt_add_one (show 0≤K₀*n/(q*d^4) by positivity)).le.trans (add_le_add_right (divcomp K₀ kn 4) _)⟩

/-- Explicit uniform price for the manuscript's maximum original-edge
read probability. The +1 in the service cap is included. -/
theorem original_read_price_scale {n d ℓ A C K₀ C_A D : ℝ} {a cap K : ℕ}
    (dg : 1≤d) (lg : 1≤ℓ) (growth : d^4≤n) (An : 0≤A)
    (Ln : 0≤C_A) (size : D≤C_A*d^2*ℓ)
    (budget : (a:ℝ)≤A*n/d^4) (mass : (cap:ℝ)≤C*n/d^3)
    (services : (K:ℝ)≤K₀*n/d^4+1) :
    let p := d/n
    let γ := (a:ℝ)/n
    2*(γ+(cap.choose 2:ℝ)*p^2)+D*(γ+K*p)
      ≤ (2*(A+C^2)+C_A*(A+K₀+1))*(ℓ/d) := by
  intro p γ
  have dp : 0<d := zero_lt_one.trans_le dg
  have np : 0<n := (pow_pos dp 4).trans_le growth
  have pp : 0≤p := div_nonneg dp.le np.le
  have seed : γ≤A/d^4 := (div_le_iff₀ np).mpr (by convert budget using 1; ring)
  have capP : (cap:ℝ)*p≤C/d^2 := by
    apply (mul_le_mul_of_nonneg_right mass pp).trans_eq
    dsimp only [p]
    field_simp
    ring
  have kp : (K:ℝ)*p≤(K₀+1)/d^3 := by
    have price : d/n≤1/d^3 := (div_le_div_iff₀ np (pow_pos dp 3)).mpr (by nlinarith only [growth])
    calc
      _ ≤ (K₀*n/d^4+1)*p := mul_le_mul_of_nonneg_right services pp
      _ = K₀/d^3+d/n := by dsimp only [p]; field_simp; ring
      _ ≤ K₀/d^3+1/d^3 := add_le_add_left price _
      _ = _ := by ring
  have pair : (cap.choose 2:ℝ)*p^2≤C^2/d^4 := by
    have choose : (cap.choose 2:ℝ)≤(cap:ℝ)^2 := by exact_mod_cast Nat.choose_le_pow cap 2
    calc
      _ ≤ (cap:ℝ)^2*p^2 := mul_le_mul_of_nonneg_right choose (sq_nonneg _)
      _ = ((cap:ℝ)*p)^2 := by ring
      _ ≤ (C/d^2)^2 := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) pp) capP _
      _ = _ := by ring
  have d34 : d^3≤d^4 := pow_le_pow_right₀ dg (by decide : 3≤4)
  have seed3 := seed.trans (div_le_div_of_nonneg_left An (pow_pos dp 3) d34)
  have part : D*(γ+K*p)≤C_A*(A+K₀+1)*(ℓ/d) := calc
    _ ≤ (C_A*d^2*ℓ)*(A/d^3+(K₀+1)/d^3) := mul_le_mul size (add_le_add seed3 kp)
      (add_nonneg (div_nonneg (Nat.cast_nonneg _) np.le) (mul_nonneg (Nat.cast_nonneg _) pp)) (by positivity)
    _ = _ := by field_simp; ring
  have d14 : d≤d^4 := (by simpa using pow_le_pow_right₀ dg (show 1≤4 by decide))
  have rate : 1/d^4≤ℓ/d := (div_le_div_of_nonneg_left zero_le_one dp d14).trans
    (div_le_div_of_nonneg_right lg dp.le)
  calc
    _ ≤ 2*(A/d^4+C^2/d^4)+C_A*(A+K₀+1)*(ℓ/d) := add_le_add
      (mul_le_mul_of_nonneg_left (add_le_add seed pair) (by norm_num)) part
    _ = 2*(A+C^2)*(1/d^4)+C_A*(A+K₀+1)*(ℓ/d) := by ring
    _ ≤ 2*(A+C^2)*(ℓ/d)+C_A*(A+K₀+1)*(ℓ/d) := add_le_add_right
      (mul_le_mul_of_nonneg_left rate (by positivity)) _
    _ = _ := by ring
end GTAll.Quenched
