import GTAll.DeadlineUniformGrowth
import GTAll.ReferenceEnvironmentData
namespace GTAll.Quenched
open Filter Topology Real MeasureTheory

/-- Every aperture produced by the displaced integer minimum vanishes
on the environment filter, including an observation-adaptive residual tolerance. -/
theorem observed_reference_aperture_vanishes {E : ℕ → Type*} [∀ n,MeasurableSpace (E n)]
    (P : ∀ n,Measure (E n)) [∀ n,IsProbabilityMeasure (P n)] {d : ℕ → ℝ}
    (grow : Tendsto d atTop atTop) (C : ℝ) (u : (Σ n,E n) → ℝ) (small : Tendsto u (environmentFilter P) (𝓝 0)) :
    Tendsto (fun i : Σ n,E n => u i+C/d i.1+1/sqrt (log i.1)) (environmentFilter P) (𝓝 0) := by
  have idx := environment_index_tendsto P
  have left := (tendsto_inv_atTop_zero.comp (grow.comp idx)).const_mul C
  have logl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have right := (Real.continuous_sqrt.tendsto 0).comp (tendsto_inv_atTop_zero.comp (logl.comp idx))
  simpa only [Function.comp_apply,Real.sqrt_inv,Real.sqrt_zero,mul_zero,add_zero,one_div,div_eq_mul_inv,one_mul] using (small.add left).add right
end GTAll.Quenched
