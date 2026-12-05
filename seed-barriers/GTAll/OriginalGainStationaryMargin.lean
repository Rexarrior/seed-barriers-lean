import GTAll.OriginalGainHighThreshold

namespace GTAll.Service
open Real Finset

/-- Numerically explicit contraction margin for the gain on the original
vertices. The floor in the paper's smaller cap is included. The two
scale payments concern only the slope displacement and the cubic tail. -/
theorem stationary_original_gain_margin {V C : Type*} [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C]
    (M : Model V C) (slow : ∀ v∈M.slow,2≤M.threshold v) {p ε ρ T slope s : ℝ}
    (pn : 0≤p) (_ep : 0<ε) (small : 4*ε≤1) (mass : 0≤ρ) (Tp : 0≤T) (_sp : 0<slope)
    (sn : 0≤s) (cap : M.massCap=⌊(1-4*ε)*min ρ T⌋₊)
    (stat : ((M.slow.filter fun v => M.threshold v=2).card:ℝ)*p^2*ρ*slope=1)
    (displ : s-slope≤ε*slope)
    (tail : s*((Fintype.card V:ℝ)*p*((M.massCap:ℝ)*p)^2*exp (M.massCap*p)/2)≤ε) :
    2*ε≤1-s*gain M p := by
  let n₂ := ((M.slow.filter fun v => M.threshold v=2).card:ℝ)
  have n₂p : 0≤n₂ := Nat.cast_nonneg _
  let b := M.massCap
  have bs : (b:ℝ)≤(1-4*ε)*ρ := by
    change (M.massCap:ℝ)≤_
    rw [cap]
    exact (Nat.floor_le (mul_nonneg (sub_nonneg.mpr small) (le_min mass Tp))).trans
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (sub_nonneg.mpr small))
  have sub : (((b-1):ℕ):ℝ)≤(b:ℝ) := by exact_mod_cast Nat.sub_le b 1
  have scaled : n₂*(((b-1):ℕ):ℝ)*p^2*s≤(1-4*ε)*(1+ε) := by
    calc
      _ = (n₂*p^2)*(((b-1):ℕ):ℝ)*s := by ring
      _ ≤ (n₂*p^2)*((1-4*ε)*ρ)*((1+ε)*slope) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (sub.trans bs) (mul_nonneg n₂p (sq_nonneg _)))
          (by linarith only [displ]) sn (mul_nonneg (mul_nonneg n₂p (sq_nonneg _)) (mul_nonneg (sub_nonneg.mpr small) mass))
      _ = ((1-4*ε)*(1+ε))*(n₂*p^2*ρ*slope) := by ring
      _ = _ := by rw [show n₂*p^2*ρ*slope=1 from stat,mul_one]
  have upper := mul_le_mul_of_nonneg_left (original_gain_upper M slow pn) sn
  change s*gain M p≤s*(n₂*(((b-1):ℕ):ℝ)*p^2+_) at upper
  nlinarith only [upper,scaled,tail,sq_nonneg ε]

/-- The Appendix A service allowance at a strictly positive contraction
margin. The cap is charged in units of s times the actual rank cap. -/
theorem original_service_allowance_price {g U b K ε C : ℝ}
    (gn : 0≤g) (_un : 0≤U) (kn : 0≤K) (cn : 0≤C) (ep : 0<ε)
    (margin : 2*ε≤1-(1+U)*g) (cap : b≤C*(1+U)*K) :
    g*(b+U*K)/(1-(1+U)*g)≤(C+1)*K/(2*ε) := by
  have den : 0<1-(1+U)*g := (by positivity : 0<2*ε).trans_le margin
  have con : (1+U)*g≤1 := by linarith only [margin,ep]
  have numerator : g*(b+U*K)≤(C+1)*K := by
    calc
      _ ≤ g*((C+1)*K*(1+U)) := mul_le_mul_of_nonneg_left (by nlinarith only [cap,kn]) gn
      _ = ((C+1)*K)*((1+U)*g) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) con
  exact (div_le_div_of_nonneg_right numerator den.le).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) margin)
end GTAll.Service
