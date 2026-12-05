import GTAll.DeadlineNominalClock

namespace GTAll.Quenched
open Real Finset

/-- The floor of the smaller of the two manuscript caps loses at most
five scale units and one vertex, with the actual minimum and floor. -/
theorem deadline_cap_rounding {ρ t ℓ : ℝ} (tp : 0≤t) (lp : 0<ℓ)
    (nearby : |ρ-t|≤(t/ℓ^2)/8) :
    let u := t/ℓ^2
    let cap := ⌊(1-4/ℓ^2)*min ρ t⌋₊
    ρ-(cap:ℝ)≤5*u+1 := by
  have u0 : 0≤t/ℓ^2 := by positivity
  have near := (abs_le.mp nearby).2
  have diff : ρ-min ρ t≤(t/ℓ^2)/8 := by
    rcases le_total ρ t with le|le
    · rw [min_eq_left le]; linarith
    · rwa [min_eq_right le]
  have price := mul_le_mul_of_nonneg_left (min_le_right ρ t) (show 0≤4/ℓ^2 by positivity)
  have id : (4/ℓ^2)*t=4*(t/ℓ^2) := by ring
  rw [id] at price
  have rounding := Nat.lt_floor_add_one ((1-4/ℓ^2)*min ρ t)
  dsimp only
  linarith only [rounding,diff,price,u0]

/-- A seven-unit margin places the true rank below the original
integer cap, even if the deterministic and stationary caps differ. -/
theorem deadline_rank_below_cap {ρ t ℓ : ℝ} (R : ℕ) (tp : 0≤t) (lp : 0<ℓ)
    (nearby : |ρ-t|≤(t/ℓ^2)/8) (large : 1≤t/ℓ^2) (rank : (R:ℝ)≤ρ-7*(t/ℓ^2)) :
    R<⌊(1-4/ℓ^2)*min ρ t⌋₊ := by
  have cap := deadline_cap_rounding tp lp nearby
  dsimp only at cap
  exact_mod_cast (show (R:ℝ)<(⌊(1-4/ℓ^2)*min ρ t⌋₊:ℕ) by linarith only [cap,large,rank])

/-- Substituting the paper's two clock budgets into the Bernstein
minimum gives the advertised scale, with an explicit exponent constant. -/
theorem deadline_clock_exponent {ℓ H e m U c C b : ℝ}
    (lp : 0<ℓ) (Hp : 0<H) (cp : 0<c) (Cp : 0<C) (bp : 0<b)
    (Up : 0<U) (margin : c*ℓ^2≤e)
    (budget : U≤C*ℓ^6/H) (minimum : b*H/ℓ^4≤m) :
    min (c^2/(32*C)) (c*b/8) * (H/ℓ^2) ≤ min (e^2/(8*(4*U))) (e/(4*(2/m))) := by
  have ee : (c*ℓ^2)^2≤e^2 := pow_le_pow_left₀ (by positivity) margin 2
  have quad : c^2/(32*C)*(H/ℓ^2)≤e^2/(8*(4*U)) := by
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ ≤ c^2/(32*C)*(H/ℓ^2)*(8*(4*(C*ℓ^6/H))) := by gcongr
      _ = (c*ℓ^2)^2 := by field_simp; ring
      _ ≤ _ := ee
  have lin : c*b/8*(H/ℓ^2)≤e/(4*(2/m)) := by
    rw [show e/(4*(2/m))=e*m/8 by field_simp; norm_num]
    have low := mul_le_mul margin minimum (show 0≤b*H/ℓ^4 by positivity) (show 0≤e from (by positivity : 0≤c*ℓ^2).trans margin)
    calc
      _ = (c*ℓ^2)*(b*H/ℓ^4)/8 := by field_simp; ring
      _ ≤ _ := by linarith only [low]
  exact le_min ((mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans quad)
    ((mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans lin)

end GTAll.Quenched
