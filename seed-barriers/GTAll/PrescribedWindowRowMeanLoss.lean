import GTAll.ERBudget
import GTAll.TypedCoefficients
import GTAll.SeedProfile

namespace GTAll.Clocks
open MeasureTheory GTAll.HitTimes GTAll.Marks GTAll.ERCenter GTAll.Prescribed GTAll.Rows

/-- Expected degree loss under the original clock and threshold laws, with its linear-in-z and quadratic-in-z parts. -/
theorem physical_row_mean_loss (j : ℕ) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (positive : ν.real {0}=0) {u : ℝ} (un : 0≤u) :
    let z := hitProb u
    j-(∫ w,inactiveEnds j u w ∂clockRowLaw j ν) ≤
      ν.real {1}*(j:ℝ)^2*z+j*z+(j:ℝ)^3*z^2/2 := by
  intro z
  let μ := lifetime.map (expired u)
  letI : IsProbabilityMeasure μ := isProbabilityMeasure_map (expired_measurable u).aemeasurable
  let m := j-1
  let q := ν.real {1}
  let g := thresholdCDF ν
  let b := bin z m g
  have par : μ.real {true}=z := expired_parameter un
  have zn : 0≤z := by rw [←par]; exact measureReal_nonneg
  have z1 : z≤1 := by rw [←par]; exact (measureReal_mono (Set.subset_univ _)).trans_eq measureReal_univ_eq_one
  have qn : 0≤q := measureReal_nonneg
  have data := GTAll.TypedMargin.atom_data ν positive
  have hit : erParameter ν μ m=b := by
    change erParameter ν μ m=bin z m (thresholdCDF ν)
    rw [←par,←threshold_crossing_real]
    exact congrArg ENNReal.toReal (threshold_binomial_parameter m ν μ).symm
  have env := GTAll.HitTimes.parameter_envelope m ν μ data.1
  change erParameter ν μ m≤g 1*(m*μ.real {true})+(m*μ.real {true})^2/2 at env
  rw [hit,par,show g 1=q from data.2.1] at env
  have bn : 0≤b := (bin_range zn z1 m (fun k => (data.2.2.2.1 k).1) (fun k => (data.2.2.2.1 k).2)).1
  have mj : (m:ℝ)≤j := by exact_mod_cast Nat.sub_le j 1
  have mz := mul_le_mul_of_nonneg_right mj zn
  have power := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg m) zn) mz 2
  have wide : b≤q*(j*z)+(j*z)^2/2 := by linarith only [env,power,mul_le_mul_of_nonneg_left mz qn]
  have times := mul_le_mul_of_nonneg_left wide (Nat.cast_nonneg (α:=ℝ) j)
  rw [inactive_mean j un ν]
  change (j:ℝ)-j*(1-z)*(1-b)≤q*(j:ℝ)^2*z+j*z+(j:ℝ)^3*z^2/2
  nlinarith only [times,mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) zn) bn]

end GTAll.Clocks
