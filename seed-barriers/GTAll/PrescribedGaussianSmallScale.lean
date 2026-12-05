import GTAll.PrescribedSparseNegativeBlocks
import GTAll.AnnealedTightMoments
namespace GTAll.Prescribed
open Filter Topology Set MeasureTheory ProbabilityTheory Real

/-- Exact standardization of any positive-variance centered Gaussian
coordinate on the original sample space. -/
theorem original_scaled_gaussian_standard {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → ℝ) (xm : Measurable X) {s : ℝ} (sp : 0<s)
    (law : P.map X=gaussianReal 0 (s^2).toNNReal) :
    P.map (fun ω => (s⁻¹)*X ω)=gaussianReal 0 1 := by
  rw [show (fun ω => s⁻¹*X ω)=(fun z : ℝ => s⁻¹*z) ∘ X from rfl,
    ←Measure.map_map (show Measurable (fun z : ℝ => s⁻¹*z) from measurable_const.mul measurable_id) xm,law,gaussianReal_map_const_mul,mul_zero]
  congr 1
  apply NNReal.eq
  change (s⁻¹)^2*((s^2).toNNReal:ℝ)=1
  rw [Real.coe_toNNReal _ (sq_nonneg _)]
  field_simp

/-- A vanishing nonnegative scale times variables with a common fixed
law vanishes in probability, also with a vanishing numerical drift. -/
theorem original_small_scale_tail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Q : Measure ℝ) [IsProbabilityMeasure Q] (Z : ℕ → Ω → ℝ) (zm : ∀ k,Measurable (Z k))
    (law : ∀ k,P.map (Z k)=Q) (s a : ℕ → ℝ) (sn : ∀ k,0≤s k)
    (small : Tendsto s atTop (𝓝 0)) (drift : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun k => P.real {ω | 1≤s k*Z k ω+a k}) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  obtain ⟨R,cheap⟩ := ((GTAll.GaussianLimit.real_tail_vanishes Q).eventually (gt_mem_nhds ep)).exists
  have tiny := (small.mul_const (R:ℝ)).add drift
  simp only [zero_mul,zero_add] at tiny
  filter_upwards [tiny.eventually (gt_mem_nhds zero_lt_one)] with k good
  let U := {z : ℝ | (R:ℝ) < |z|}
  have incl : {ω | 1≤s k*Z k ω+a k}⊆Z k ⁻¹' U := by
    intro ω large
    by_contra no
    have v : |Z k ω|≤R := le_of_not_gt no
    have room := mul_le_mul_of_nonneg_left ((le_abs_self _).trans v) (sn k)
    change 1≤s k*Z k ω+a k at large
    change s k*R+a k<1 at good
    linarith only [room,large,good]
  have eq : P.real (Z k ⁻¹' U)=Q.real U := by
    rw [←law k]
    exact (map_measureReal_apply (zm k) (show MeasurableSet U from measurableSet_lt measurable_const measurable_id.abs)).symm
  rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg]
  exact (measureReal_mono (μ:=P) incl).trans_lt (eq.trans_lt cheap)

/-- The one-sided miss probability for standardized Gaussian
increments is strictly smaller than one, uniformly in the block. -/
theorem standard_normal_miss_one : (gaussianReal 0 1).real (Ici (-1:ℝ))<1 := by
  have hm : MeasurableSet (Iio (-1:ℝ)) := measurableSet_Iio
  have pos : 0<(gaussianReal 0 1).real (Iio (-1:ℝ)) := by
    apply lt_of_le_of_ne measureReal_nonneg
    intro h
    have n := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp h.symm
    have cont := gaussianReal_absolutelyContinuous' (0:ℝ) one_ne_zero n
    rw [Real.volume_Iio] at cont
    exact ENNReal.top_ne_zero cont
  rw [←compl_Iio,measureReal_compl hm,measureReal_univ_eq_one]
  linarith only [pos]
end GTAll.Prescribed
