import Hypercube.MarkedStructure
import Hypercube.SyncTime

namespace Hypercube.ExteriorSections
open MarkedFamily (Cube zeroCube)

/-- The finite marked exterior data supplied at the start of the eight-block recursion. -/
structure Base (m q : ℕ) extends MarkedFamily.Family (2*m) where
  width_ge : 4 ≤ 2*m
  width_le : 2*m ≤ 10
  center : Cube (2*m)
  localized : ∀ z x, (z,x) ∈ paid →
    Time.dist (Fin.append z x) (Fin.append zeroCube center) ≤ 8
  lowWeight : Time.dist (fun i : Fin 4 => center (Fin.castLE width_ge i)) zeroCube = q

end Hypercube.ExteriorSections
