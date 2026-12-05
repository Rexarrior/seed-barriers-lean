import GTAll.PrescribedWindowClockRanks
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
namespace GTAll.Clocks
open Set MeasureTheory Real

noncomputable def firstHitCDF (j : ℕ) (q u : ℝ) := q*(1-exp (-(j:ℝ)*u))
noncomputable def firstHitDensity (j : ℕ) (q u : ℝ) := q*j*exp (-(j:ℝ)*u)
noncomputable def firstHitHazard (j : ℕ) (q u : ℝ) := firstHitDensity j q u/(1-firstHitCDF j q u)

/-- The actual first-hit probability before revealing the threshold label
and its continuously differentiable extension from nonnegative times. -/
theorem physical_first_hit_cdf_derivative (j : ℕ) (ν : Measure ℕ) [IsProbabilityMeasure ν] (u : ℝ) :
    (0≤u → ((clockRowLaw j ν).map (firstOrdinaryHit j u)).real {true}=firstHitCDF j (ν.real {1}) u) ∧
    HasDerivAt (firstHitCDF j (ν.real {1})) (firstHitDensity j (ν.real {1}) u) u := by
  constructor
  · intro non
    rw [first_ordinary_hit_mass j non ν,firstHitCDF,hitProb,sub_sub_cancel,←exp_nat_mul]
    congr 2; ring
  · let z : ℝ := -(j:ℝ)
    have e := ((hasDerivAt_id u).const_mul z).exp
    have h := ((hasDerivAt_const u (1:ℝ)).sub e).const_mul (ν.real {1})
    convert h using 1; dsimp [firstHitCDF,firstHitDensity,z]; ring

/-- Its conditional hazard is finite and at most j*q at every nonnegative
time, including the endpoints q=0 and q=1. -/
theorem physical_first_hit_hazard_bound (j : ℕ) {q u : ℝ} (qn : 0≤q) (qu : q≤1) (un : 0≤u) :
    0<1-firstHitCDF j q u ∧ 0≤firstHitHazard j q u ∧ firstHitHazard j q u≤q*j := by
  let e := exp (-(j:ℝ)*u)
  have ep : 0<e := exp_pos _
  have eu : e≤1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) un)
  have left : 0≤1-q := sub_nonneg.mpr qu
  have right : 0≤1-e := sub_nonneg.mpr eu
  have lower : e≤1-firstHitCDF j q u := by
    change e≤1-q*(1-e)
    nlinarith only [mul_nonneg left right]
  have denom := ep.trans_le lower
  have coeff : 0≤q*j := mul_nonneg qn (Nat.cast_nonneg _)
  refine ⟨denom,div_nonneg (mul_nonneg coeff ep.le) denom.le,(div_le_iff₀ denom).mpr ?_⟩
  exact mul_le_mul_of_nonneg_left lower coeff

/-- A fixed large-degree cutoff before all vertices, times and degree rows
gives the paper's uniform constant under the physical threshold-one atom. -/
theorem original_uniform_first_hit_hazard (c C : ℝ) (cn : 0≤c) :
    ∀ᶠ d : ℝ in Filter.atTop,∀ j : ℕ,|(j:ℝ)-d|≤C*sqrt d →
      ∀ ν : Measure ℕ,[IsProbabilityMeasure ν] → ν.real {1}=(1-c/d)/d →
      ∀ u : ℝ,0≤u → firstHitHazard j (ν.real {1}) u≤2 := by
  have grow : Filter.Tendsto sqrt Filter.atTop Filter.atTop := by
    change Filter.Tendsto (fun x : ℝ => sqrt x) Filter.atTop Filter.atTop
    simpa only [sqrt_eq_rpow] using (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2))
  filter_upwards [Filter.eventually_gt_atTop (0:ℝ),grow.eventually_ge_atTop C] with d dp wide
  intro j band ν _ atom u un
  have env := (abs_le.mp band).2
  have cap : (j:ℝ)≤2*d := by
    have paid := mul_le_mul_of_nonneg_right wide (sqrt_nonneg d)
    rw [mul_self_sqrt dp.le] at paid
    linarith only [env,paid]
  have first : ν.real {1}≤1/d := atom.trans_le (div_le_div_of_nonneg_right (sub_le_self _ (div_nonneg cn dp.le)) dp.le)
  apply (physical_first_hit_hazard_bound j measureReal_nonneg measureReal_le_one un).2.2.trans
  calc ν.real {1}*j ≤ (1/d)*(2*d) := mul_le_mul first cap (Nat.cast_nonneg _) (one_div_pos.mpr dp).le
       _ = 2 := by field_simp
end GTAll.Clocks
