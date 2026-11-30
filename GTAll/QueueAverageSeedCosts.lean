import GTAll.QueueTruncatedRank
import GTAll.HistoryMixture

namespace GTAll.Quenched
open MeasureTheory

/-- Average the fixed-seed estimate while keeping the terminal rank tail
joint across seeds and edge words. The conditional bound is required only
almost surely for the seed law, as exact cardinality holds on its support. -/
theorem average_frozen_queue_costs {S Ω : Type*} [Fintype S] [Fintype Ω]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (σ : Measure S) [IsProbabilityMeasure σ] (P : Measure Ω) [IsProbabilityMeasure P]
    (bad : Set (S × Ω)) (X : S → Ω → ℝ) (seed profile : S → ℝ)
    {w a b u v tail : ℝ} (wp : 0<w) (bn : 0≤b)
    (frozen : ∀ᵐ s ∂σ,(∫ x,X s x ∂P)≤P.real {x | (s,x)∈bad}+(seed s+a+b*profile s)/w)
    (ms : (∫ s,seed s ∂σ)≤u) (mp : (∫ s,profile s ∂σ)≤v) (overflow : (σ.prod P).real bad≤tail) :
    (∫ z,X z.1 z.2 ∂σ.prod P)≤tail+(u+a+b*v)/w := by
  have mb : MeasurableSet bad := MeasurableSet.of_discrete
  have slice : (σ.prod P).real bad=∫ s,P.real {x | (s,x)∈bad} ∂σ := by
    rw [←integral_indicator_one mb]
    apply (integral_prod _ ((integrable_const (μ:=σ.prod P) (1:ℝ)).indicator mb)).trans
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun s => integral_indicator_one
      (MeasurableSet.of_discrete : MeasurableSet {x : Ω | (s,x)∈bad}))
  rw [integral_prod _ Integrable.of_finite]
  apply (integral_mono_ae Integrable.of_finite Integrable.of_finite frozen).trans
  rw [integral_add Integrable.of_finite Integrable.of_finite,←slice,integral_div,
    integral_add Integrable.of_finite Integrable.of_finite,integral_add Integrable.of_finite Integrable.of_finite,
    integral_const,measureReal_univ_eq_one,one_smul,integral_const_mul]
  exact add_le_add overflow (div_le_div_of_nonneg_right
    (add_le_add (add_le_add_right ms a) (mul_le_mul_of_nonneg_left mp bn)) wp.le)

end GTAll.Quenched
