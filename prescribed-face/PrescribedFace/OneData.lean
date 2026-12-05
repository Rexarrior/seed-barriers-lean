import PrescribedFace.Certificate
namespace Hypercube.PrescribedFace.Base3_0_1
open Marked
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def paid : List ℕ := [1]
private def times : Table := (.leaf 0x0)
private theorem block0 : checkBlock (verify 1 3 (markedSeed 0 paid) times.get) 1 0 = true := by decide +kernel
private theorem cert : checkBlock (verify 1 3 (markedSeed 0 paid) times.get) 1 0 = true := block0
theorem works : Works 3 0 1 (paidSet 0 1 paid) :=
  works_of_certificate (by decide) cert
theorem upper : H 3 0 1 ≤ 1 := certified_upper (p := paid) (k := 1) (by decide) cert
end Hypercube.PrescribedFace.Base3_0_1

namespace Hypercube.PrescribedFace.Base3_1_1
open Marked
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def paid : List ℕ := [2, 3]
private def times : Table := (.leaf 0x0)
private theorem block0 : checkBlock (verify 2 3 (markedSeed 1 paid) times.get) 2 0 = true := by decide +kernel
private theorem cert : checkBlock (verify 2 3 (markedSeed 1 paid) times.get) 2 0 = true := block0
theorem works : Works 3 1 1 (paidSet 1 1 paid) :=
  works_of_certificate (by decide) cert
theorem upper : H 3 1 1 ≤ 2 := certified_upper (p := paid) (k := 1) (by decide) cert
end Hypercube.PrescribedFace.Base3_1_1

namespace Hypercube.PrescribedFace.Cross3_2_1
open Marked
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def paid : List ℕ := [7]
private def times : Table := (.leaf 0x10001000000)
def seed (x : ℕ) := decide (x < 2^1 ∨ x % 2^1 = 0) || paid.contains x
private theorem block0 : checkBlock (verify 3 3 seed times.get) 3 0 = true := by decide +kernel
private theorem cert : checkBlock (verify 3 3 seed times.get) 3 0 = true := block0
theorem fills : OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube.Percolates
    (OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube.hypercube 3) 3
    {v | ∃ x < 2^3, bits 3 x = v ∧ seed x = true} :=
  percolates_of_certificate (fun x hx hs => ⟨x,hx,rfl,hs⟩) cert
end Hypercube.PrescribedFace.Cross3_2_1
