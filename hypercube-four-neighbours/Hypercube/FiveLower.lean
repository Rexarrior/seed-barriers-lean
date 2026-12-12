import Hypercube.FiveClean

open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube

namespace Hypercube
theorem lower_five : 14 ≤ m (hypercube 5) 4 := minimum_lower FiveClean.lower
end Hypercube
