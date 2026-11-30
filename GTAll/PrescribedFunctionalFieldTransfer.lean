import GTAll.PrescribedPathMeshExpectation
namespace GTAll.Prescribed
open Set Filter Topology MeasureTheory Real

/-- Transfer a bounded unit-Lipschitz path statistic across a uniform
outer-probability error on varying rows. The full-time supremum itself
need not be measurable. -/
theorem path_test_transfer_on_varying_rows {Ω : ℕ → Type*} [∀ n,MeasurableSpace (Ω n)]
    (P : ∀ n,Measure (Ω n)) [∀ n,IsProbabilityMeasure (P n)] (X Y : ∀ n,Ω n → ℝ → ℝ)
    (R : ℝ) (Φ : (ℝ → ℝ) → ℝ) (bound : ∀ f,|Φ f|≤1)
    (lip : ∀ f g δ,(∀ t∈Icc 0 R,|f t-g t|≤δ) → |Φ f-Φ g|≤δ)
    (xm : ∀ n,Measurable fun w => Φ (X n w)) (ym : ∀ n,Measurable fun w => Φ (Y n w))
    (close : ∀ ε>0,∀ η>0,∀ᶠ n in atTop,(P n).real {w | ∃ t∈Icc 0 R,3*ε≤|X n w t-Y n w t|}<η) :
    Tendsto (fun n => dist (∫ w,Φ (Y n w) ∂P n) (∫ w,Φ (X n w) ∂P n)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  let z := ε/8
  have zp : 0<z := by dsimp [z]; positivity
  filter_upwards [close z zp z zp] with n few
  let A w := Φ (X n w)
  let B w := Φ (Y n w)
  let D := {w | 3*z < |A w-B w|}
  have dm : MeasurableSet D := measurableSet_lt measurable_const (((xm n).sub (ym n)).abs)
  have sub : D⊆{w | ∃ t∈Icc 0 R,3*z≤|X n w t-Y n w t|} := by
    intro w h
    by_contra no
    have diff := lip (X n w) (Y n w) (3*z) (fun t ht => (lt_of_not_ge fun e => no ⟨t,ht,e⟩).le)
    exact (not_lt_of_ge diff) h
  have small := (measureReal_mono (μ:=P n) sub).trans_lt few
  have ia : Integrable A (P n) := (integrable_const (1:ℝ)).mono' (xm n).aestronglyMeasurable (.of_forall (fun w => by
    simpa only [Real.norm_eq_abs] using bound (X n w)))
  have ib : Integrable B (P n) := (integrable_const (1:ℝ)).mono' (ym n).aestronglyMeasurable (.of_forall (fun w => by
    simpa only [Real.norm_eq_abs] using bound (Y n w)))
  have iD := (integrable_const (μ:=P n) (2:ℝ)).indicator dm
  have est := integral_mono (ia.sub ib).abs ((integrable_const (3*z)).add iD)
    (fun w => show |A w-B w|≤3*z+D.indicator (fun _ => 2) w by
      by_cases h : w∈D
      · rw [indicator_of_mem h]
        exact (abs_sub _ _).trans (by linarith only [bound (X n w),bound (Y n w),zp])
      · rw [indicator_of_not_mem h,add_zero]; exact le_of_not_gt h)
  change (∫ w, |A w-B w| ∂P n) ≤ ∫ w, 3*z+D.indicator (fun _ => 2) w ∂P n at est
  rw [integral_add (integrable_const _) iD,integral_const,integral_indicator dm,setIntegral_const] at est
  simp only [measureReal_univ_eq_one,one_smul,smul_eq_mul] at est
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg,dist_comm,Real.dist_eq,←integral_sub ia ib]
  apply (abs_integral_le_integral_abs.trans est).trans_lt
  dsimp only [z] at *
  linarith only [small,ep]
end GTAll.Prescribed
