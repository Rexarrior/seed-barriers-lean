import GTAll.ReferenceMovingSignProbability
namespace GTAll.GaussianLimit
open Set MeasureTheory ProbabilityTheory Real Filter Topology

/-- Exact upper bound quoted for a closed Gaussian strip of width 2u. -/
theorem printed_gaussian_strip_price {c : ℝ} (cp : 0<c) (x u : ℝ) (up : 0≤u) :
    (gaussianReal 0 ⟨c,cp.le⟩).real {y | |x+y|≤u}≤2*u/sqrt (2*π*c) := by
  let v : NNReal := ⟨c,cp.le⟩
  have nz : v≠0 := fun h => cp.ne' (congrArg NNReal.toReal h)
  let a := -x-u
  let b := -x+u
  have ab : a≤b := by dsimp only [a,b]; linarith only [up]
  have same : {y : ℝ | |x+y|≤u}=Icc a b := by
    ext y
    change |x+y|≤u ↔ -x-u≤y ∧ y≤-x+u
    rw [abs_le]
    constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith only [h,k]
  let K := (sqrt (2*π*c))⁻¹
  have density (y : ℝ) : gaussianPDFReal 0 v y≤K := by
    rw [gaussianPDFReal]
    change K*exp (- (y-0)^2/(2*c))≤K
    have h : - (y-0)^2/(2*c)≤0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
    exact (mul_le_mul_of_nonneg_left (exp_le_one_iff.mpr h) (inv_nonneg.mpr (sqrt_nonneg _))).trans_eq (mul_one _)
  rw [same,Measure.real,gaussianReal_apply_eq_integral 0 nz,ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg 0 v))]
  have cmp := setIntegral_mono_on (s:=Icc a b) (integrable_gaussianPDFReal 0 v).integrableOn
    (integrableOn_const.mpr (Or.inr measure_Icc_lt_top)) measurableSet_Icc (fun y _ => density y)
  refine cmp.trans_eq ?_
  rw [setIntegral_const,volume_real_Icc_of_le ab,smul_eq_mul]
  dsimp only [a,b,K]
  ring

/-- On every weakly convergent family the limiting price of the fixed strip
has the printed constant even when the finite laws have atoms. -/
theorem weak_limit_printed_gaussian_strip {ι : Type*} (l : Filter ι) (μ : ι → ProbabilityMeasure ℝ)
    {c : ℝ} (cp : 0<c) (x u : ℝ) (up : 0≤u)
    (weak : Tendsto μ l (𝓝 (⟨gaussianReal 0 ⟨c,cp.le⟩,inferInstance⟩ : ProbabilityMeasure ℝ))) :
    ∃ p≤2*u/sqrt (2*π*c),Tendsto (fun i => (μ i : Measure ℝ).real {y | |x+y|≤u}) l (𝓝 p) := by
  let Q := gaussianReal 0 ⟨c,cp.le⟩
  let A := {y : ℝ | |x+y|≤u}
  refine ⟨Q.real A,printed_gaussian_strip_price cp x u up,?_⟩
  have same : A=Icc (-x-u) (-x+u) := by
    ext y
    change |x+y|≤u ↔ -x-u≤y ∧ y≤-x+u
    rw [abs_le]
    constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith only [h,k]
  have ac := gaussianReal_absolutelyContinuous (0:ℝ) (show (⟨c,cp.le⟩:NNReal)≠0 from fun h => cp.ne' (congrArg NNReal.toReal h))
  have nul : Q (frontier A)=0 := by
    rw [same,frontier_Icc (show -x-u≤-x+u by linarith only [up])]
    exact ac (Set.Finite.measure_zero (Set.toFinite _) _)
  have lim := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' weak nul
  exact (ENNReal.tendsto_toReal (measure_ne_top Q A)).comp lim

theorem printed_gaussian_characteristic {c : ℝ} (cp : 0<c) (t : ℝ) :
    charFun (gaussianReal 0 ⟨c,cp.le⟩) t=Complex.exp (-((c:ℂ)*(t:ℂ)^2/2)) := by
  simp [charFun_gaussianReal]
end GTAll.GaussianLimit
