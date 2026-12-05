import GTAll.AnnealedLateRank
import GTAll.AnnealedLateExponents
import GTAll.ERBudget

namespace GTAll.ERCenter
open Finset MeasureTheory GTAll.Rows GTAll.Marks GTAll.HitTimes GTAll.ERFixedMargin
open Classical

/-- Model-to-exponent transfer at a true rank of G(n,p). The threshold-one
atom supplies the sharper variance envelope in the small-density zone. -/
theorem physical_late_rank_price {n : ℕ} (S : Finset (Fin n)) (t : ℕ) (ν : Measure ℕ) (μ : Measure Bool)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] {d q a f ε : ℝ} (np : 0<(n:ℝ))
    (d1 : 1≤d) (ap : 0<a) (fp : 0<f) (rate : μ.real {true}=d/n)
    (zero : thresholdCDF ν 0=0) (ordinary : thresholdCDF ν 1≤1/d)
    (arg : 1≤d^3*((t:ℝ)/n)) (middle : (t:ℝ)/n≤ε/d → a*(d*((t:ℝ)/n))^2≤erParameter ν μ t-(t:ℝ)/n)
    (late : ε/d≤(t:ℝ)/n → f≤erParameter ν μ t-(t:ℝ)/n)
    (exponent : q≤min (a^2/(4+2*a/3)) (f^2/(2*(1+f/3)))) :
    let P := (Measure.pi (fun _ : Fin n => ν)).prod (innovationLaw n (Fin n) μ)
    P.real {w | (S.card:ℝ)+lastingCount S w.1 (fullTape S w.1 w.2) t-t≤0}≤
      2*Real.exp (-(q*n/d^5)) := by
  let z := (t:ℝ)/n
  let Q := erParameter ν μ t
  let m : ℝ := Fintype.card {v : Fin n // v∉S}
  let V := m*Q*(1-Q)
  have dp := zero_lt_one.trans_le d1
  have Q0 : 0≤Q := measureReal_nonneg
  haveI : IsProbabilityMeasure (binomLaw (Fin t) μ) := isProbabilityMeasure_map (measurable_of_countable _).aemeasurable
  have Q1 : Q≤1 := measureReal_le_one
  have m0 : 0≤m := Nat.cast_nonneg _
  have mn : m≤n := by
    dsimp only [m]
    exact_mod_cast ((Fintype.card_le_of_injective _ (Subtype.val_injective (p:=fun v : Fin n => v∉S))).trans_eq (Fintype.card_fin n))
  have v0 : 0≤V := mul_nonneg (mul_nonneg m0 Q0) (sub_nonneg.mpr Q1)
  have vQ : V≤n*Q := (mul_le_of_le_one_right (mul_nonneg m0 Q0) (sub_le_self _ Q0)).trans
    (mul_le_mul_of_nonneg_right mn Q0)
  have zn : (n:ℝ)*z=t := by dsimp only [z]; field_simp
  have zp : 0<z := lt_of_not_ge (fun hz =>
    (not_le_of_gt (zero_lt_one : (0:ℝ)<1)) (arg.trans (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg dp.le _) hz)))
  have lift : (n:ℝ)*(Q-z)≤meanLine S ν μ t := by
    simp only [meanLine,Fintype.card_fin]
    change (n:ℝ)*(Q-z)≤S.card+(n-S.card:ℝ)*Q-t
    linarith only [zn,mul_nonneg (Nat.cast_nonneg S.card : (0:ℝ)≤S.card) (sub_nonneg.mpr Q1)]
  have mulRate {x y : ℝ} (le : x≤y) : x*n/d^5≤y*n/d^5 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right le np.le) (pow_nonneg dp.le _)
  by_cases h : z≤ε/d
  · let e := a*n*d^2*z^2
    have ep : 0<e := by dsimp only [e]; positivity
    have drift : e≤meanLine S ν μ t := (le_of_eq_of_le (by dsimp only [e]; ring)
      (mul_le_mul_of_nonneg_left (middle h) np.le)).trans lift
    have env := parameter_envelope t ν μ zero
    dsimp only at env
    rw [rate] at env
    have eq : (t:ℝ)*(d/n)=d*z := by dsimp only [z]; ring
    rw [eq] at env
    have lin : thresholdCDF ν 1*(d*z)≤z :=
      (mul_le_mul_of_nonneg_right ordinary (mul_nonneg dp.le zp.le)).trans_eq (by field_simp)
    have bd : V≤n*(z+d^2*z^2/2) := vQ.trans (mul_le_mul_of_nonneg_left
      (env.trans (by rw [mul_pow]; exact add_le_add_right lin _)) np.le)
    have ex := (mulRate (exponent.trans (min_le_left _ _))).trans (middle_bernstein_exponent np d1 zp ap arg v0 bd)
    exact (nonpositive_rank_tail S t ν μ ep drift).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by simpa only [neg_div] using neg_le_neg ex)) (by norm_num))
  · have drift : f*n≤meanLine S ν μ t :=
      (le_of_eq_of_le (mul_comm ..) (mul_le_mul_of_nonneg_left (late (le_of_not_ge h)) np.le)).trans lift
    have bd := vQ.trans (mul_le_of_le_one_right np.le Q1)
    have ex := (mulRate (exponent.trans (min_le_right _ _))).trans (final_bernstein_exponent np d1 fp v0 bd)
    exact (nonpositive_rank_tail S t ν μ (mul_pos fp np) drift).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by simpa only [neg_div] using neg_le_neg ex)) (by norm_num))

end GTAll.ERCenter
