import GTAll.PrescribedTwoThresholdPopulation
import GTAll.TypedCoefficients
namespace GTAll.Prescribed
open Filter Topology Real MeasureTheory GTAll.ERCenter

/-- The second finite difference of the constructed positive threshold
law tends to one even though its threshold-one atom is exactly prescribed. -/
theorem filler_second_difference_limit (c : ℝ) (d : ℕ → ℝ) (dg : Tendsto d atTop atTop) :
    let ν n := twoThresholdPopulation c (d n)
    Tendsto (fun n => thresholdCDF (ν n) 2-2*thresholdCDF (ν n) 1) atTop (𝓝 1) := by
  intro ν
  have oneMass : Tendsto (fun n => (ν n).real {1}) atTop (𝓝 0) := by
    have v : Tendsto (fun n => c/d n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop dg
    have lim := ((tendsto_const_nhds (x:=(1:ℝ))).sub v).div_atTop dg
    exact lim.congr' ((two_threshold_population_atoms c 0 zero_lt_one d dg).mono fun n h => h.2.1.symm)
  have twoMass : Tendsto (fun n => (ν n).real {2}) atTop (𝓝 1) := by
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    filter_upwards [two_threshold_population_atoms c (1-ε/2) (by linarith) d dg] with n atom
    have top : (ν n).real {2}≤1 := measureReal_le_one
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr top)]
    linarith only [atom.2.2,ep]
  have diff := twoMass.sub oneMass
  rw [sub_zero] at diff
  apply diff.congr'
  filter_upwards [two_threshold_population_atoms c 0 zero_lt_one d dg] with n atom
  exact (GTAll.TypedMargin.atom_data (ν n) atom.1).2.2.1.symm
end GTAll.Prescribed
