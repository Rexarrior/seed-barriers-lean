import GTAll.AnnealedTightMoments
import Mathlib.Probability.Distributions.Gaussian

namespace GTAll.GaussianLimit
open MeasureTheory ProbabilityTheory Filter Topology Set Real

noncomputable def standardCDF (y : ℝ) := (gaussianReal 0 1).real (Iic y)

/-- The probability in the manuscript, explicitly as the CDF of N(0,1),
with the exact sign and standard-deviation normalization. -/
theorem centered_gaussian_tail {c : ℝ} (cp : 0<c) (x : ℝ) :
    (gaussianReal 0 ⟨c,cp.le⟩).real (Ici (-x))=standardCDF (x/sqrt c) := by
  have w := sqrt_pos.mpr cp
  let v : NNReal := ⟨c,cp.le⟩
  have scaled : (gaussianReal 0 1).map (fun y : ℝ => -(sqrt c)*y)=gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext
      simp [v,sq_sqrt cp.le]
  change (gaussianReal 0 v).real (Ici (-x))=_
  rw [←scaled,map_measureReal_apply (show Measurable (fun y : ℝ => -(sqrt c)*y) by fun_prop) measurableSet_Ici]
  congr 1
  ext y
  change (-x≤ -(sqrt c)*y) ↔ y≤x/sqrt c
  rw [le_div_iff₀ w]
  constructor <;> intro h <;> linarith only [h,mul_comm (sqrt c) y]

theorem gaussian_upper_tail_limit (μ : ℕ → ProbabilityMeasure ℝ) {c : ℝ} (cp : 0<c)
    (chars : ∀ t : ℝ,Tendsto (fun n => charFun (μ n : Measure ℝ) t) atTop
      (𝓝 (Complex.exp (-((c*t^2:ℝ):ℂ)/2))))
    (B : ℝ) (bp : 0≤B) (mom : ∀ᶠ n in atTop, Integrable (fun x : ℝ => x^2) (μ n : Measure ℝ) ∧
      (∫ x : ℝ,x^2 ∂(μ n : Measure ℝ))≤B) (x : ℝ) :
    Tendsto (fun n => (μ n : Measure ℝ).real (Ici (-x))) atTop (𝓝 (standardCDF (x/sqrt c))) := by
  let v : NNReal := ⟨c,cp.le⟩
  let ν : ProbabilityMeasure ℝ := ⟨gaussianReal 0 v,inferInstance⟩
  have cv (t : ℝ) : charFun (ν : Measure ℝ) t=Complex.exp (-((c*t^2:ℝ):ℂ)/2) := by
    change charFun (gaussianReal 0 v) t=_
    rw [charFun_gaussianReal]
    push_cast
    congr 1
    simp [v,neg_div]
  have lim := weak_limit_of_bounded_moments μ ν (fun t => (cv t).symm ▸ chars t) B bp mom
  have ac := gaussianReal_absolutelyContinuous (0:ℝ) (show v≠0 from fun hv => cp.ne' (congrArg NNReal.toReal hv))
  have nul : (ν : Measure ℝ) (frontier (Ici (-x)))=0 := by
    rw [frontier_Ici]
    exact ac (measure_singleton (-x))
  have tail := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' lim nul
  have r := (ENNReal.tendsto_toReal (measure_ne_top (ν : Measure ℝ) _)).comp tail
  exact (centered_gaussian_tail cp x) ▸ r

end GTAll.GaussianLimit
