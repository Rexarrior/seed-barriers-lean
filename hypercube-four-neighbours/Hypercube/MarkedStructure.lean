import Hypercube.Budget
import Hypercube.Dynamics
import Hypercube.Extension

namespace Hypercube.MarkedFamily
open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube

abbrev Cube (d : Nat) := Fin d → Bool
abbrev zeroCube {d : Nat} : Cube d := fun _ => false
abbrev adj (d : Nat) := (hypercube d).Adj

structure Family (n : Nat) where
  paid : Finset (Cube 3 × Cube n)
  cost : paid.card ≤ Budget.marked n
  fills : Extension.Fills 4 (Extension.Box (adj 3) (adj n)) (fun v => v.1 = zeroCube ∨ v ∈ paid)
  outer : Fin 4 → Cube 3
  helper : Fin 4 → Cube n
  placed : ∀ i, (outer i,helper i) ∈ paid
  single : ∀ i, adj 3 zeroCube (outer i)
  low : ∀ i j, j.val < 4 → helper i j = decide (i.val = j.val)
  zeros : ∀ i j, 12 ≤ n → n-8 ≤ j.val → helper i j = false
  only : ∀ v ∈ paid, adj 3 zeroCube v.1 → ∃ i, v = (outer i,helper i)
  outside : ∀ v ∈ paid, v.1 ≠ zeroCube

end Hypercube.MarkedFamily
