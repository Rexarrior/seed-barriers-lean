import GTAll.AnnealedLateTheorem
import GTAll.DeadlineDecay
import GTAll.ConvergeWindowRates
import GTAll.ERRegime

namespace GTAll.ERCenter
open Finset MeasureTheory Filter Topology Real GTAll.Marks GTAll.Quenched

/-- Passing from the virtual continued queue to the closure on the true
graph uses only its value zero at the actual extinction rank. -/
theorem closure_from_floor_requires_zero {n : ℕ} (S : Finset (Fin n)) (w : (Fin n → ℕ) × Innovations n (Fin n))
    (x y : ℝ) (early : ⌊x⌋₊≤(closure (graph w.2.1) w.1 S).card)
    (late : (closure (graph w.2.1) w.1 S).card<⌈y⌉₊) :
    ∃ t : ℕ,⌊x⌋₊≤t ∧ t≤⌊y⌋₊ ∧
      (S.card:ℝ)+lastingCount S w.1 (fullTape S w.1 w.2) t-t≤0 := by
  let T := (closure (graph w.2.1) w.1 S).card
  have stop := (full_extinction (n:=n) (by simp only [Fintype.card_fin,le_refl]) S w.1 w.2).1
  have endRank : T≤⌊y⌋₊ := Nat.le_floor ((Nat.lt_ceil.mp late).le)
  refine ⟨T,early,endRank,?_⟩
  change (S.card:ℝ)+lastingCount S w.1 (fullTape S w.1 w.2) T-T≤0
  exact_mod_cast (show (S.card:ℤ)+(lastingCount S w.1 (fullTape S w.1 w.2) T:ℤ)-T≤0 from stop.le)

theorem closure_between_requires_zero {n : ℕ} (S : Finset (Fin n)) (w : (Fin n → ℕ) × Innovations n (Fin n))
    (x y : ℝ) (early : ⌈x⌉₊<(closure (graph w.2.1) w.1 S).card)
    (late : (closure (graph w.2.1) w.1 S).card<⌈y⌉₊) :
    ∃ t : ℕ,⌊x⌋₊≤t ∧ t≤⌊y⌋₊ ∧
      (S.card:ℝ)+lastingCount S w.1 (fullTape S w.1 w.2) t-t≤0 :=
  closure_from_floor_requires_zero S w x y ((Nat.floor_le_ceil x).trans early.le) late

/-- The printed late-band cost tends to zero faster than any fixed power
of the population on the stated open upper growth range. -/
theorem annealed_late_error_decay {d : ℕ → ℝ} {b : ℝ} (bp : 0<b)
    (pos : ∀ᶠ n in atTop,0<d n)
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0)) (j : ℕ) :
    Tendsto (fun n : ℕ => (n:ℝ)^j*(2*(n+1)*exp (-(b*n/(d n)^5)))) atTop (𝓝 0) := by
  have large := deadline_error_decay 2 b 1 bp zero_lt_one pos upper j
  have logs := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  apply squeeze_zero' (Eventually.of_forall (fun n => by positivity)) _ large
  filter_upwards [pos,logs.eventually_ge_atTop 1] with n dp log1
  have lower := le_mul_of_one_le_right (pow_nonneg dp.le 5) (one_le_pow₀ (n:=10) log1)
  have x := div_le_div_of_nonneg_left (mul_nonneg bp.le (Nat.cast_nonneg n)) (pow_pos dp 5) lower
  have ex := Real.exp_le_exp.mpr (neg_le_neg x)
  simp only [neg_div,neg_mul] at *
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (Nat.cast_nonneg n) j)
  exact (mul_le_mul_of_nonneg_left ex (by positivity)).trans (le_add_of_nonneg_right (by positivity))

end GTAll.ERCenter
