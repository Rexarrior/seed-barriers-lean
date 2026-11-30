import GTAll.QuenchedBoundedEnvironmentMean
namespace GTAll.Quenched
open Set MeasureTheory Filter Topology

private theorem unit_interval_integrable {Ω : Type*} [MeasurableSpace Ω] (η : Measure Ω) [IsProbabilityMeasure η]
    (F : Ω → ℝ) (fm : Measurable F) (hr : ∀ ω,F ω∈Icc (0:ℝ) 1) : Integrable F η :=
  (integrable_const (1:ℝ)).mono' fm.aestronglyMeasurable
    (.of_forall (fun ω => (Real.norm_of_nonneg (hr ω).1).le.trans (hr ω).2))

/-- A bounded joint trial price can be averaged over the very same continuous
clock and countable observation. Replacing its row on the exceptional
projection gate costs at most the probability of that gate. -/
theorem clock_integral_through_observation_gate {E Ω : ℕ → Type*}
    [∀ n,Countable (E n)] [∀ n,MeasurableSpace (E n)] [∀ n,MeasurableSingletonClass (E n)]
    [∀ n,MeasurableSpace (Ω n)] (P : ∀ n,Measure (E n)) [∀ n,IsProbabilityMeasure (P n)]
    (η : ∀ n,Measure (Ω n)) [∀ n,IsProbabilityMeasure (η n)]
    (F : ∀ n,E n → Ω n → ℝ) (Y : ∀ n,E n → ℝ) (good : (Σ n,E n) → Prop)
    (fm : ∀ n e,Measurable (F n e)) (fr : ∀ n e ω,F n e ω∈Icc (0:ℝ) 1)
    (yr : ∀ n e,Y n e∈Icc (0:ℝ) 1)
    (gate : ∀ᶠ i in environmentFilter P,good i)
    (on : ∀ᶠ n in atTop,∀ e,good ⟨n,e⟩ → (∫ ω,F n e ω ∂η n)=Y n e)
    (vanish : Tendsto (fun n => ∫ e,Y n e ∂P n) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω,∫ e,F n e ω ∂P n ∂η n) atTop (𝓝 0) := by
  classical
  let bad n := {e : E n | ¬good ⟨n,e⟩}
  have bc : Tendsto (fun n => (P n).real (bad n)) atTop (𝓝 0) := gate
  have lim := vanish.add bc
  rw [add_zero] at lim
  apply squeeze_zero' (.of_forall (fun n => integral_nonneg (fun ω => integral_nonneg (fun e => (fr n e ω).1)))) _ lim
  filter_upwards [on] with n eq
  let G (z : E n × Ω n) := F n z.1 z.2
  have gm : Measurable G := (measurable_from_prod_countable (f:=fun z : Ω n × E n => G (z.2,z.1)) (fm n)).comp measurable_swap
  have gi := unit_interval_integrable ((P n).prod (η n)) G gm (fun z => fr n z.1 z.2)
  let b := (bad n).indicator (fun _ => (1:ℝ))
  have bi : Integrable b (P n) := (integrable_const _).indicator (bad n).to_countable.measurableSet
  have yi := unit_interval_integrable (P n) (Y n) (measurable_of_countable _) (yr n)
  have cap e : (∫ ω,F n e ω ∂η n)≤Y n e+b e := by
    by_cases h : e∈bad n
    · rw [show b e=1 from indicator_of_mem h _]
      have hi := unit_interval_integrable (η n) (F n e) (fm n e) (fr n e)
      have bound : (∫ ω,F n e ω ∂η n)≤1 :=
        (integral_mono hi (integrable_const (1:ℝ)) (fun ω => (fr n e ω).2)).trans_eq (by simp)
      linarith only [bound,(yr n e).1]
    · rw [show b e=0 from indicator_of_not_mem h _,add_zero,eq e (not_not.mp h)]
  have pay := integral_mono gi.integral_prod_left (yi.add bi) cap
  change (∫ e,∫ ω,F n e ω ∂η n ∂P n)≤∫ e,Y n e+b e ∂P n at pay
  rw [integral_add yi bi,show (∫ e,b e ∂P n)=(P n).real (bad n) from integral_indicator_one (bad n).to_countable.measurableSet] at pay
  exact (integral_integral_swap (μ:=P n) (ν:=η n) (f:=F n) gi).symm.le.trans pay

end GTAll.Quenched
