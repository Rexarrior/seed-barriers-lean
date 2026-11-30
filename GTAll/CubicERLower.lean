import GTAll.CubicLocalTests

namespace GTAll.CubicPassage
open GTAll.CubicFold GTAll.ERFixedMargin GTAll.ERCenter GTAll.Rows GTAll.Marks GTAll.HitTimes Finset MeasureTheory
set_option autoImplicit false

/-- The signed center test on the integer rank of the original ER exploration
    implies the cubic lower-side graph bound, including the one-rank loss. -/
theorem er_lower_cubic {n : ℕ} [Nonempty (Fin n)] (S : Finset (Fin n)) (ν : Measure ℕ) (μ : Measure Bool)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] {d T γ c M B K L s : ℝ}
    (dp : 0<d) (tp : 0<T) (cp : 0<c) (gp : 0<γ) (g1 : γ≤1) (rate : μ.real {true}=d/n)
    (q0 : thresholdCDF ν 0=0) (q1 : thresholdCDF ν 1≤1/d)
    (mono : MonotoneOn (fun z => GTAll.ERCenter.response (thresholdCDF ν) (d*z)) (I T d))
    (center : Certificate c M T d B K L (fun z => GTAll.ERCenter.response (thresholdCDF ν) (d*z)) s)
    (small : M/d≤γ*c/4) (size : 1+T≤(γ*c/16)*n/d^3)
    (lower : (S.card:ℝ)≤(1-γ)*(n*(A B K L/d^3))) :
    let r := γ*c/16
    let P := (Measure.pi (fun _ : Fin n => ν)).prod (innovationLaw n (Fin n) μ)
    P.real {w | T*n/d^2<((closure (graph w.2.1) w.1 S).card:ℝ)}≤16*(T+T^2/2)/r^2*d^4/n := by
  let F := fun z => GTAll.ERCenter.response (thresholdCDF ν) (d*z)
  let k := ⌊(n:ℝ)*s⌋₊
  let r := γ*c/16
  have rp : 0<r := by dsimp [r]; positivity
  have np : 0<(n:ℝ) := by exact_mod_cast (Fintype.card_fin n ▸ Fintype.card_pos (α:=Fin n))
  have ss : s∈I T d := ⟨center.peak.interior.1.le,center.peak.interior.2.le⟩
  have a1 : (S.card:ℝ)/n≤1 := (div_le_one np).mpr (by exact_mod_cast (card_le_univ S).trans_eq (Fintype.card_fin n))
  have drift := (all_seed_drifts center cp dp np gp g1 small S.card).1 lower
  have test := rounded_low mono np ss a1 drift
  have inc : k≤⌊(n:ℝ)*(T/d^2)⌋₊ := Nat.floor_mono (mul_le_mul_of_nonneg_left ss.2 np.le)
  have zt : d^2*((k:ℝ)/n)≤T := by
    have rr := (le_div_iff₀ (pow_pos dp 2)).mp test.1.2
    linarith only [rr,mul_comm (d^2) ((k:ℝ)/n)]
  have err := (abs_le.mp (er_rank_mean S ν μ dp rate k)).2
  have neg : meanLine S ν μ k≤ -(r*n/d^3) := by
    have fact : -(n:ℝ)*(γ*c/(8*d^3))= -2*(r*n/d^3) := by dsimp [r]; ring
    have t := test.2
    rw [fact] at t
    linarith only [err,t,zt,size]
  let Z := {w : ((Fin n) → ℕ) × Innovations n (Fin n) | ∃ t≤⌊(n:ℝ)*(T/d^2)⌋₊,r*n/d^3< |centeredCount S ν μ t w|}
  have prob := cubic_er_early (m:=n) S ν μ dp tp rp q0 q1 (by simpa using rate)
  simp only [Fintype.card_fin] at prob
  apply (measureReal_mono (s₂:=Z) ?_).trans prob
  intro w large
  have z := Nat.floor_le (mul_nonneg np.le ss.1)
  have cap : (k:ℝ)≤T*n/d^2 := z.trans (by convert mul_le_mul_of_nonneg_left ss.2 np.le using 1; ring)
  have pass : k<(closure (graph w.2.1) w.1 S).card := by exact_mod_cast cap.trans_lt large
  have pos := (full_extinction (n:=n) (by simp) S w.1 w.2).2 k pass
  have split : 0<(S.card:ℝ)+lastingCount S w.1 (fullTape S w.1 w.2) k-k := by exact_mod_cast pos
  rw [count_split] at split
  exact ⟨k,inc,(by linarith only [neg,split] : r*n/d^3<centeredCount S ν μ k w).trans_le (le_abs_self _)⟩
end GTAll.CubicPassage
