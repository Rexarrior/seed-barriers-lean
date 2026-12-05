import GTAll.PrescribedBrownianCutMinimum
import GTAll.FiniteEventIndicatorLimit
namespace GTAll.Prescribed
open Set Filter Topology MeasureTheory GTAll.Path

/-- A drifted compact survival probability varies continuously with the
additive shift at every level avoided by the actual compact minimum. -/
theorem compact_survival_continuous_at_shift {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (f : Ω → ℝ → ℝ) (coord : ∀ t,Measurable (fun ω => f ω t))
    {R : ℝ} (rn : 0≤R) (paths : ∀ᵐ ω ∂P,ContinuousOn (f ω) (Icc 0 R)) (x : ℝ)
    (avoid : P {ω | sInf ((fun t => x+f ω t) '' Icc 0 R)=0}=0) :
    ContinuousAt (fun y : ℝ => P.real {ω | 0<sInf ((fun t => y+f ω t) '' Icc 0 R)}) x := by
  let V (ω : Ω) := ⨅ q : ℕ×ℕ,f ω (mesh rn q.1 q.2).val
  have vm : Measurable V := Measurable.iInf (fun q => coord _)
  let A (y : ℝ) := {ω | 0<y+V ω}
  have am (y) : MeasurableSet (A y) := measurableSet_lt measurable_const (vm.const_add y)
  have eq : ∀ᵐ ω ∂P,∀ y : ℝ,sInf ((fun t => y+f ω t) '' Icc 0 R)=y+V ω := by
    filter_upwards [paths] with ω path y
    exact shifted_minimum_from_countable_mesh rn (f ω) path y
  have nz : ∀ᵐ ω ∂P,sInf ((fun t => x+f ω t) '' Icc 0 R)≠0 := by rw [ae_iff]; simpa only [not_not] using avoid
  have no := finite_event_probability_limit (𝓝 x) (am x) am (by
    filter_upwards [eq,nz] with ω regular non
    rw [regular x] at non
    have lim : Tendsto (fun y : ℝ => y+V ω) (𝓝 x) (𝓝 (x+V ω)) := tendsto_id.add_const _
    rcases lt_or_gt_of_ne non with neg|pos
    · filter_upwards [lim.eventually (gt_mem_nhds neg)] with y small
      exact iff_of_false (not_lt.mpr small.le) (not_lt.mpr neg.le)
    · filter_upwards [lim.eventually (lt_mem_nhds pos)] with y big
      exact iff_of_true big pos)
  have realLim := (ENNReal.tendsto_toReal (measure_ne_top P (A x))).comp no
  have value (y : ℝ) : P.real {ω | 0<sInf ((fun t => y+f ω t) '' Icc 0 R)}=P.real (A y) :=
    measureReal_congr (eq.mono (fun ω h => by change (0<sInf ((fun t => y+f ω t) '' Icc 0 R))=(0<y+V ω); rw [h y]))
  simp only [ContinuousAt,value]
  exact realLim
end GTAll.Prescribed
