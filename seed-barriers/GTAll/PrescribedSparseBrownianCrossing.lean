import GTAll.PrescribedGaussianSmallScale
namespace GTAll.Prescribed
open Set Real Filter Topology MeasureTheory ProbabilityTheory

/-- The original Gaussian increments on shrinking disjoint intervals
force a crossing below any fixed linear-plus-quadratic drift near
zero. All distribution hypotheses are ordinary coordinate or increment
laws at deterministic times. No extremum law is assumed. -/
theorem gaussian_sparse_drift_crossing {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (B : ℝ → Ω → ℝ) (bm : ∀ t,Measurable (B t)) (t s h : ℕ → ℝ)
    (sp : ∀ k,0<s k) (hp : ∀ k,0<h k)
    (step : ∀ k,(s k)^2=t k-t (k+1)) (inner : ∀ k,(h k)^2=t (k+1))
    (times : ∀ k,P.map (B (t (k+1)))=gaussianReal 0 (t (k+1)).toNNReal)
    (increments : ∀ k,P.map (fun ω => B (t k) ω-B (t (k+1)) ω)=gaussianReal 0 (t k-t (k+1)).toNNReal)
    (indep : iIndepFun (fun k ω => B (t k) ω-B (t (k+1)) ω) P)
    (tiny : Tendsto (fun k => h k/s k) atTop (𝓝 0))
    (L : ℝ) (drift : Tendsto (fun k => (-L*t k+(t k)^2/2)/s k) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P,∃ k,B (t k) ω-L*t k+(t k)^2/2<0 := by
  let Z (k : ℕ) (ω : Ω) := (s k)⁻¹*(B (t k) ω-B (t (k+1)) ω)
  let Y (k : ℕ) (ω : Ω) := (h k)⁻¹*B (t (k+1)) ω
  let a (k : ℕ) := (-L*t k+(t k)^2/2)/s k
  let err (k : ℕ) (ω : Ω) := (h k/s k)*Y k ω+a k
  let Q := gaussianReal 0 1
  have ym (k) : Measurable (Y k) := (bm _).const_mul _
  have zm (k) : Measurable (Z k) := ((bm _).sub (bm _)).const_mul _
  have lawY (k) : P.map (Y k)=Q := original_scaled_gaussian_standard P _ (bm _) (hp k) (by rw [inner,times])
  have lawZ (k) : P.map (Z k)=Q := original_scaled_gaussian_standard P _ ((bm _).sub (bm _)) (sp k) (by rw [step,increments])
  have independent : iIndepFun Z P := indep.comp (fun k z => (s k)⁻¹*z) (fun _ => measurable_id.const_mul _)
  have remainder := original_small_scale_tail P Q Y ym lawY (fun k => h k/s k) a
    (fun k => div_nonneg (hp k).le (sp k).le) tiny drift
  have miss (k) : P.real ((Z k) ⁻¹' Ici (-1))≤Q.real (Ici (-1)) := by
    rw [←lawZ k,map_measureReal_apply (zm k) measurableSet_Ici]
  have hit := sparse_negative_observation P Z err 1 independent measureReal_nonneg standard_normal_miss_one miss remainder
  filter_upwards [hit] with ω neg
  obtain ⟨k,cross⟩ := neg
  refine ⟨k,?_⟩
  have eq : (s k)*(Z k ω+err k ω)=B (t k) ω-L*t k+(t k)^2/2 := by
    dsimp only [Z,err,Y,a]
    field_simp [(hp k).ne',(sp k).ne']
    ring
  rw [←eq]
  exact mul_neg_of_pos_of_neg (sp k) cross
end GTAll.Prescribed
