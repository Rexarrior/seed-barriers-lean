import Hypercube.Platform
import Hypercube.Small
import Hypercube.FiveLower
import Hypercube.Q5

/-! The minimum cardinality of a four-neighbour percolating set in every hypercube. -/
namespace Hypercube
open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube

theorem exact_five : m (hypercube 5) 4 = 14 := le_antisymm upper_5 lower_five

/-- The exact minimum also covers dimensions below the threshold and the exceptional 5-cube. -/
theorem exact_minimum : ExactMinimum := by
  intro d
  by_cases hd : d < 4
  · simpa [exactValue,hd] using small_exact d hd
  by_cases h5 : d = 5
  · subst d; exact exact_five
  · simpa [exactValue,hd,h5] using platform_statement d (by omega) h5

end Hypercube
