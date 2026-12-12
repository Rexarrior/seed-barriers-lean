import Hypercube.Rank
import Hypercube.Odd
import Hypercube.Q7
import Hypercube.Q9
import Hypercube.Q11

/-! The ceiling formula on the domain of the Open Problem Garden statement. -/
namespace Hypercube
open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube

/-- The ceiling formula in the original problem, with its precise dimension hypotheses. -/
theorem platform_statement : PlatformStatement := by
  intro d hd hne
  refine le_antisymm ?_ (rank_lower d)
  change m (hypercube d) 4 ≤ Budget.target d
  by_cases he : d % 2 = 0
  · exact Even.upper _ hd he
  by_cases hbig : 17 ≤ d
  · exact Odd.upper d hbig (by omega)
  have h : d = 7 ∨ d = 9 ∨ d = 11 ∨ d = 13 ∨ d = 15 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact upper_7
  · exact upper_9
  · exact upper_11
  · exact Odd.upper13
  · exact Odd.upper15

end Hypercube
