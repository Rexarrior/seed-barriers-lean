import Hypercube.Encoded
open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube
open Hypercube.Marked
namespace Hypercube
-- Initial vertices for dimensions 6 through 15 are from Noel, arXiv:2604.15534, §4.
private def seeds6 : List Nat := [33, 34, 3, 4, 39, 10, 45, 46, 48, 18, 53, 54, 23, 24, 59, 60, 29, 30]
private def times6 : Table := (.fork (.leaf 0x100020300010100000303040102000300010100010200030304000502000104) (.leaf 0x201000401000203030004050001010003000405000303040405050603040005))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked6 : checkBlock (verifyAt 6 (fun x => seeds6.contains x) times6.get) 6 0 = true := by
  decide +kernel

theorem upper_6 : m (hypercube 6) 4 ≤ 18 := encoded_upper _ _ (certified checked6)
end Hypercube
