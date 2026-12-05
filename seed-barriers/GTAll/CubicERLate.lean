import GTAll.CubicLate
import GTAll.ERThresholdLaw

namespace GTAll.CubicPassage
open GTAll.Rows Set Filter
set_option autoImplicit false

/-- A single lower bound on the actual binomial response at every late rank.
    No Poisson approximation is needed on the late interval. -/
theorem er_late {q β ε : ℝ} (qp : 0<q) (bq : β<q) (ep : 0<ε) :
    ∃ m : ℝ,0<m ∧ ∀ᶠ d : ℝ in atTop,∀ {n : ℝ} (k : ℕ) (g : ℕ → ℝ),
      0<n → d/n≤1 → 6≤k → (∀ j,0≤g j) → (∀ j,3≤j → q≤g j) →
      (k:ℝ)/n∈Icc (ε/d) β → m≤bin (d/n) k g-k/n := by
  obtain ⟨U,eU,large⟩ := choose_late_scale qp bq ep
  let a := q*(ε/(12+ε))^3
  have ap : 0<a := by dsimp [a]; positivity
  refine ⟨min (a/2) ((q-β)/2),lt_min (by positivity) (half_pos (sub_pos.mpr bq)),?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (2*U/a)] with d d1 dA
  intro n k g np rate k6 non mass rank
  have dp : 0<d := by linarith
  have value (t : ℝ) (t0 : 0≤t) (time : t/d≤(k:ℝ)/n) : q*(t/(12+t))^3≤bin (d/n) k g := by
    have h := (div_le_iff₀ dp).mp time
    have mu : t≤(k:ℝ)*(d/n) := by convert h using 1; ring
    apply le_trans _ (er_three_hit (div_nonneg dp.le np.le) rate qp.le t0 k k6 mu g non mass)
    apply mul_le_mul_of_nonneg_left _ qp.le
    apply pow_le_pow_left₀ (div_nonneg t0 (by linarith))
    exact div_le_div_of_nonneg_left t0 (by linarith) (by linarith)
  by_cases first : (k:ℝ)/n≤U/d
  · have h := value ε ep.le rank.1
    have small : U/d≤a/2 := (div_le_iff₀ dp).mpr (by linarith only [(div_le_iff₀ ap).mp dA,mul_comm d a])
    change a≤_ at h
    exact (min_le_left _ _).trans (by linarith only [first,small,h])
  · have h := value U (ep.le.trans eU) (le_of_lt (lt_of_not_ge first))
    exact (min_le_right _ _).trans (by linarith only [large,h,rank.2])
end GTAll.CubicPassage
