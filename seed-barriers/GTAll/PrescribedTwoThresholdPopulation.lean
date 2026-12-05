import GTAll.CubeProbability
import GTAll.PrescribedDegree
namespace GTAll.Prescribed
open Set Filter Topology MeasureTheory GTAll.Revealment

private noncomputable def positiveCut (c d : ℝ) := min 1 (max 0 ((1-c/d)/d))
private theorem cut_nonnegative (c d : ℝ) : 0≤positiveCut c d :=
  le_min zero_le_one (le_max_left _ _)
private def thresholdLabel (b : Bool) : ℕ := if b then 1 else 2

/-- A bona fide probability measure for every row, including small or zero
population sizes. Its eventually exact two masses give the required sparse
one-threshold law without an auxiliary distributional assumption. -/
noncomputable def twoThresholdPopulation (c d : ℝ) : Measure ℕ :=
  (coin (positiveCut c d) (min_le_left _ _)).map thresholdLabel

instance (c d : ℝ) : IsProbabilityMeasure (twoThresholdPopulation c d) :=
  isProbabilityMeasure_map (measurable_of_countable thresholdLabel).aemeasurable

theorem two_threshold_population_atoms (c q : ℝ) (hq : q<1) (d : ℕ → ℝ) (grow : Tendsto d atTop atTop) :
    ∀ᶠ n in atTop,(twoThresholdPopulation c (d n)).real {0}=0 ∧
    (twoThresholdPopulation c (d n)).real {1}=(1-c/d n)/d n ∧ q≤(twoThresholdPopulation c (d n)).real {2} := by
  have vanish : Tendsto (fun n => c/d n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop grow
  have near : Tendsto (fun n => (1-c/d n)/d n) atTop (𝓝 0) :=
    ((tendsto_const_nhds (x:= (1:ℝ))).sub vanish).div_atTop grow
  have p0 : thresholdLabel ⁻¹' {0} = ∅ := by ext b; cases b <;> simp [thresholdLabel]
  have p1 : thresholdLabel ⁻¹' {1} = {true} := by ext b; cases b <;> simp [thresholdLabel]
  have p2 : thresholdLabel ⁻¹' {2} = {false} := by ext b; cases b <;> simp [thresholdLabel]
  filter_upwards [near.eventually (gt_mem_nhds zero_lt_one),near.eventually (gt_mem_nhds (sub_pos.mpr hq)),
    vanish.eventually (gt_mem_nhds zero_lt_one),grow.eventually_gt_atTop 0] with n small gap frac dp
  have nonneg := div_nonneg (sub_nonneg.mpr frac.le) dp.le
  have clipped : positiveCut c (d n)=(1-c/d n)/d n := by
    unfold positiveCut; rw [max_eq_right nonneg,min_eq_right small.le]
  have atoms (k : ℕ) := map_measureReal_apply (μ:=coin (positiveCut c (d n)) (min_le_left _ _))
    (measurable_of_countable thresholdLabel) (measurableSet_singleton k)
  unfold twoThresholdPopulation
  rw [atoms 0,p0,measureReal_empty,atoms 1,p1,coin_atom _ (cut_nonnegative _ _) _ true,
    atoms 2,p2,coin_atom _ (cut_nonnegative _ _) _ false]
  change 0=0 ∧ positiveCut c (d n)=_ ∧ q≤1-positiveCut c (d n)
  rw [clipped]
  exact ⟨rfl,rfl,by linarith only [gap]⟩
/-- The strict slack needed to construct two-atom fillers already follows
from the original model on any diverging-degree sequence. -/
theorem threshold_two_floor_below_one (c q : ℝ) (d : ℕ → ℝ) (grow : Tendsto d atTop atTop)
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)]
    (atoms : ∀ᶠ n in atTop,(ν n).real {1}=(1-c/d n)/d n ∧ q≤(ν n).real {2}) : q<1 := by
  have small : Tendsto (fun n => c/d n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop grow
  obtain ⟨n,p,dp,frac⟩ := (atoms.and ((grow.eventually_gt_atTop 0).and (small.eventually (gt_mem_nhds zero_lt_one)))).exists
  have positive : 0<(ν n).real {1} := by rw [p.1]; exact div_pos (sub_pos.mpr frac) dp
  have disj : Disjoint ({1}:Set ℕ) {2} := by simp
  have union : (ν n).real (({1}:Set ℕ)∪{2})≤1 := measureReal_le_one
  rw [measureReal_union disj (measurableSet_singleton _)] at union
  linarith only [p.2,positive,union]
end GTAll.Prescribed
