import GTAll.QuenchedSharedClockPhaseJensen
namespace GTAll.Quenched
open MeasureTheory

/-- After integrating the exact private seeds, the squared shared-clock
phase error is paid by the seed-averaged one-copy costs. The clock
distribution may be continuous and the null event per seed may differ. -/
theorem seed_clock_phase_aggregation {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    [Fintype S] [MeasurableSingletonClass S]
    (σ : Measure S) (η : Measure Ω) [IsProbabilityMeasure σ] [IsProbabilityMeasure η]
    (F H : S → Ω → ℂ) (fm : ∀ s,Measurable (F s)) (hm : ∀ s,Measurable (H s))
    (fb : ∀ s ω,‖F s ω‖≤1) (hb : ∀ s ω,‖H s ω‖≤1) (cost : S → ℝ)
    (row : ∀ s,(∫ ω,‖F s ω-H s ω‖^2 ∂η)≤cost s) :
    (∫ ω,‖(∫ s,F s ω ∂σ)-(∫ s,H s ω ∂σ)‖^2 ∂η)≤∫ s,cost s ∂σ := by
  let X (z : S × Ω) := F z.1 z.2
  let Y (z : S × Ω) := H z.1 z.2
  have mx : Measurable X := (measurable_from_prod_countable (f:=fun z : Ω × S => F z.2 z.1) fm).comp measurable_swap
  have my : Measurable Y := (measurable_from_prod_countable (f:=fun z : Ω × S => H z.2 z.1) hm).comp measurable_swap
  have j := shared_clock_phase_jensen σ η X Y mx my (fun z => fb z.1 z.2) (fun z => hb z.1 z.2)
  have int : Integrable (fun z => ‖X z-Y z‖^2) (σ.prod η) := (integrable_const (4:ℝ)).mono'
    ((mx.sub my).norm.pow_const 2).aestronglyMeasurable (.of_forall fun z => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have b : ‖X z-Y z‖≤2 := (norm_sub_le ..).trans (by linarith only [fb z.1 z.2,hb z.1 z.2])
      exact (pow_le_pow_left₀ (norm_nonneg _) b 2).trans_eq (by norm_num))
  rw [integral_prod _ int] at j
  exact j.trans (integral_mono Integrable.of_finite Integrable.of_finite row)
end GTAll.Quenched
