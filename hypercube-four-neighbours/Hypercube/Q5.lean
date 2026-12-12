import Hypercube.Encoded
open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube
open Hypercube.Marked
namespace Hypercube
-- Initial vertices for dimensions 6 through 15 are from Noel, arXiv:2604.15534, §4.
private def seeds5 : List Nat := [3, 5, 6, 9, 10, 12, 15, 17, 18, 20, 23, 24, 27, 29]
private def times5 : Table := (.leaf 0x102000100010100000101000100000100010100010000010100000100010102)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked5 : checkBlock (verifyAt 5 (fun x => seeds5.contains x) times5.get) 5 0 = true := by
  decide +kernel

theorem upper_5 : m (hypercube 5) 4 ≤ 14 := encoded_upper _ _ (certified checked5)
end Hypercube
