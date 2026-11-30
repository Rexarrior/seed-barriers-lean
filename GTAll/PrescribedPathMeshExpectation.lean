import GTAll.PrescribedPathMeshTests
namespace GTAll.Prescribed
open Set MeasureTheory Real

/-- A possibly nonmeasurable supremum over time can be used as an outer
probability bound. The actual test discrepancy is measurable and contained
in that oscillation bad set. -/
theorem compact_mesh_test_mean_error {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ → ℝ) (coords : ∀ t,Measurable (fun ω => X ω t)) (Φ : (ℝ → ℝ) → ℝ)
    (R : ℝ) (rp : 0<R) (N : ℕ) (np : 0<N) (bound : ∀ f,|Φ f|≤1)
    (lip : ∀ f g δ,(∀ t∈Icc 0 R,|f t-g t|≤δ) → |Φ f-Φ g|≤δ)
    (observable : Measurable (fun ω => Φ (X ω))) (ε : ℝ) (ep : 0≤ε) :
    let view (ω : Ω) := boundedMeshTest R N Φ bound lip (fun i => X ω (i.val*(R/N)))
    let bad := {ω | ∃ s∈Icc 0 R,∃ t∈Icc 0 R,|t-s|≤R/N ∧ ε≤|X ω t-X ω s|}
    |(∫ ω,Φ (X ω) ∂P)-(∫ ω,view ω ∂P)|≤ε+2*P.real bad := by
  intro view bad
  let Y ω := Φ (X ω)-view ω
  let E := {ω | ε < |Y ω|}
  have me : Measurable view := (boundedMeshTest R N Φ bound lip).continuous.measurable.comp (measurable_pi_lambda _ fun i => coords _)
  have ym : Measurable Y := observable.sub me
  have em : MeasurableSet E := measurableSet_lt measurable_const ym.abs
  have vbound (ω : Ω) : |view ω|≤1 := bound _
  have yf (ω : Ω) : |Y ω|≤2 := (abs_sub _ _).trans (by linarith only [bound (X ω),vbound ω])
  have sub : E⊆bad := by
    intro ω distance
    by_contra good
    have osc (s : ℝ) (hs : s∈Icc 0 R) (t : ℝ) (ht : t∈Icc 0 R) (gap : |t-s|≤R/N) :
        |X ω t-X ω s|≤ε :=
      (lt_of_not_ge (fun h => good ⟨s,hs,t,ht,gap,h⟩)).le
    exact (not_lt_of_ge (path_test_mesh_error rp np Φ bound lip (X ω) ε osc)) distance
  have i₁ : Integrable (fun ω => Φ (X ω)) P := (integrable_const (1:ℝ)).mono' observable.aestronglyMeasurable
    (.of_forall fun ω => by simpa only [Real.norm_eq_abs] using bound (X ω))
  have i₂ : Integrable view P := (integrable_const (1:ℝ)).mono' me.aestronglyMeasurable
    (.of_forall fun ω => by simpa only [Real.norm_eq_abs] using vbound ω)
  have ie := (integrable_const (μ:=P) (2:ℝ)).indicator em
  have dom (ω : Ω) : |Y ω|≤ε+E.indicator (fun _ => (2:ℝ)) ω := by
    by_cases hit : ω∈E
    · rw [indicator_of_mem hit]; linarith only [yf ω,ep]
    · rw [indicator_of_not_mem hit,add_zero]; exact le_of_not_gt hit
  rw [←integral_sub i₁ i₂]
  have est := integral_mono (i₁.sub i₂).abs ((integrable_const _).add ie) dom
  change (∫ x,|Y x| ∂P)≤∫ x,ε+E.indicator (fun _ => (2:ℝ)) x ∂P at est
  rw [integral_add (integrable_const _) ie,integral_const,integral_indicator em,setIntegral_const] at est
  simp only [measureReal_univ_eq_one,one_smul,smul_eq_mul] at est
  exact ((abs_integral_le_integral_abs (μ:=P)).trans est).trans (by
    linarith only [measureReal_mono (μ:=P) sub])
end GTAll.Prescribed
