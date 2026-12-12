import Hypercube

open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube

-- Check the expanded statements as well as their dependencies.
example : ∀ d : ℕ, 4 ≤ d → d ≠ 5 →
    m (hypercube d) 4 = (d * (d ^ 2 + 3 * d + 14) + 23) / 24 + 1 :=
  Hypercube.platform_statement

example : m (hypercube 5) 4 = 14 := Hypercube.exact_five

example : ∀ d : ℕ, m (hypercube d) 4 =
    if d < 4 then 2 ^ d else if d = 5 then 14
    else (d * (d ^ 2 + 3 * d + 14) + 23) / 24 + 1 :=
  Hypercube.exact_minimum

#print axioms Hypercube.platform_statement
#print axioms Hypercube.exact_five
#print axioms Hypercube.exact_minimum
