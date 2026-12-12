import Hypercube.Encoded
open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube
open Hypercube.Marked
namespace Hypercube
-- Initial vertices for dimensions 6 through 15 are from Noel, arXiv:2604.15534, §4.
private def seeds7 : List Nat := [2, 7, 11, 13, 21, 25, 26, 38, 42, 44, 55, 56, 59, 67, 79, 81, 82, 84, 93, 98, 100, 103, 105, 110, 115, 124]
private def times7 : Table := (.fork (.fork (.leaf 0x130d14011400150f120013121513160d001213001513161011111211161417) (.leaf 0xb0a0c07000701000e090d000f080e010c010d06010000010f000e0510010f00)) (.fork (.leaf 0x1514161514001516000901001314141516151716151616170100000500151516) (.leaf 0x809070005060001070806010007010007000003040301020601050401000001)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked7 : checkBlock (verifyAt 7 (fun x => seeds7.contains x) times7.get) 7 0 = true := by
  decide +kernel

theorem upper_7 : m (hypercube 7) 4 ≤ 26 := encoded_upper _ _ (certified checked7)
end Hypercube
