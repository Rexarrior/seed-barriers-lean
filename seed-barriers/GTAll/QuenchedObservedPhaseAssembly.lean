import GTAll.QuenchedBoundedEnvironmentMean
namespace GTAll.Quenched
open MeasureTheory Filter Set Topology

/-- An observation gate of probability tending to one costs its actual
complement probability in the mean-square inequality. -/
theorem phase_error_integral_on_observed_gate {E : ℕ → Type*}
    [∀ n,Countable (E n)] [∀ n,MeasurableSpace (E n)] [∀ n,MeasurableSingletonClass (E n)]
    (P : ∀ n,Measure (E n)) [∀ n,IsProbabilityMeasure (P n)]
    (S V C R : (Σ n,E n) → ℝ) (good : (Σ n,E n) → Prop)
    (sg : ∀ᶠ i in environmentFilter P,good i)
    (sr : ∀ i,S i∈Icc (0:ℝ) 4)
    (non : ∀ᶠ n in atTop,∀ e : E n,0≤V ⟨n,e⟩ ∧ 0≤C ⟨n,e⟩ ∧ 0≤R ⟨n,e⟩)
    (inte : ∀ᶠ n in atTop,Integrable (fun e => V ⟨n,e⟩) (P n) ∧
      Integrable (fun e => C ⟨n,e⟩) (P n) ∧ Integrable (fun e => R ⟨n,e⟩) (P n))
    (row : ∀ᶠ n in atTop,∀ e : E n,good ⟨n,e⟩ → S ⟨n,e⟩≤V ⟨n,e⟩+(2*C ⟨n,e⟩+2*R ⟨n,e⟩))
    (v : ∀ ε>0,∀ᶠ n in atTop,(∫ e,V ⟨n,e⟩ ∂P n)≤ε)
    (c : Tendsto (fun n => ∫ e,C ⟨n,e⟩ ∂P n) atTop (𝓝 0))
    (r : Tendsto (fun n => ∫ e,R ⟨n,e⟩ ∂P n) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ e,S ⟨n,e⟩ ∂P n) atTop (𝓝 0) := by
  classical
  let bad (n : ℕ) := {e : E n | ¬good ⟨n,e⟩}
  have bl : Tendsto (fun n => (P n).real (bad n)) atTop (𝓝 0) := sg
  have sum0 := ((c.const_mul 2).add (r.const_mul 2)).add (bl.const_mul 4)
  simp only [mul_zero,add_zero] at sum0
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  have half := half_pos ep
  filter_upwards [v _ half,sum0.eventually (gt_mem_nhds half),inte,non,row] with n var small integrable positive estimate
  let tag := (bad n).indicator (fun _ => (4:ℝ))
  have it : Integrable tag (P n) := (integrable_const _).indicator (Set.to_countable _).measurableSet
  have im : Integrable (fun e => S ⟨n,e⟩) (P n) := (integrable_const (4:ℝ)).mono' (measurable_of_countable _).aestronglyMeasurable
    (.of_forall (fun e => (Real.norm_of_nonneg (sr ⟨n,e⟩).1).le.trans (sr ⟨n,e⟩).2))
  have cap (e : E n) : S ⟨n,e⟩≤V ⟨n,e⟩+(2*C ⟨n,e⟩+2*R ⟨n,e⟩)+tag e := by
    by_cases h : e∈bad n
    · rw [show tag e=4 from indicator_of_mem h _]
      linarith only [(sr ⟨n,e⟩).2,(positive e).1,(positive e).2.1,(positive e).2.2]
    · rw [show tag e=0 from indicator_of_not_mem h _,add_zero]
      exact estimate e (not_not.mp h)
  have sumInt := (integrable.2.1.const_mul 2).add (integrable.2.2.const_mul 2)
  have paid := integral_mono im ((integrable.1.add sumInt).add it) cap
  change (∫ e,S ⟨n,e⟩ ∂P n)≤∫ e,V ⟨n,e⟩+(2*C ⟨n,e⟩+2*R ⟨n,e⟩)+tag e ∂P n at paid
  have int₁ := integral_add (integrable.1.add sumInt) it
  have int₂ := integral_add integrable.1 sumInt
  simp only [Pi.add_apply] at int₁ int₂
  rw [int₁,int₂,
    integral_add (integrable.2.1.const_mul 2) (integrable.2.2.const_mul 2),integral_const_mul,integral_const_mul,
    show (∫ e,tag e ∂P n)=4*(P n).real (bad n) by simp only [tag,integral_indicator (bad n).to_countable.measurableSet,setIntegral_const,smul_eq_mul,mul_comm]] at paid
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun e => (sr ⟨n,e⟩).1)]
  linarith only [paid,small,var]
end GTAll.Quenched
