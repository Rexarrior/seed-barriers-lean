import PrescribedFace.Certificate

namespace Hypercube.PrescribedFace.Cross3_2_3
open Marked
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def paid : List ℕ := [27, 29]
private def times : Table := (.leaf 0x506000500050100040503040304020004050304030402000000000000000000)
def seed (x : ℕ) := decide (x < 2^3 ∨ x % 2^3 = 0) || paid.contains x
private theorem block0 : checkBlock (verify 5 3 seed times.get) 5 0 = true := by decide +kernel
private theorem cert : checkBlock (verify 5 3 seed times.get) 5 0 = true := block0
theorem fills : OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube.Percolates
    (OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube.hypercube 5) 3
    {v | ∃ x < 2^5, bits 5 x = v ∧ seed x = true} :=
  percolates_of_certificate (fun x hx hs => ⟨x,hx,rfl,hs⟩) cert
end Hypercube.PrescribedFace.Cross3_2_3

namespace Hypercube.PrescribedFace.Cross3_3_2
open Marked
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def paid : List ℕ := [15, 23]
private def times : Table := (.leaf 0x504040006050500000303000504040000030300050404000102020000000000)
def seed (x : ℕ) := decide (x < 2^2 ∨ x % 2^2 = 0) || paid.contains x
private theorem block0 : checkBlock (verify 5 3 seed times.get) 5 0 = true := by decide +kernel
private theorem cert : checkBlock (verify 5 3 seed times.get) 5 0 = true := block0
theorem fills : OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube.Percolates
    (OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube.hypercube 5) 3
    {v | ∃ x < 2^5, bits 5 x = v ∧ seed x = true} :=
  percolates_of_certificate (fun x hx hs => ⟨x,hx,rfl,hs⟩) cert
end Hypercube.PrescribedFace.Cross3_3_2

namespace Hypercube.PrescribedFace.Cross3_3_4
open Marked
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def paid : List ℕ := [57, 60, 90, 103]
private def times : Table := (.fork (.fork (.leaf 0xd040c000c050b000e030d000d040c0000010500030204000302040000000000) (.leaf 0xc0b0b0a0b0a0a090d000c050c050b06090a0809080907080403050400000000)) (.fork (.leaf 0xe0d0d0c0d0c0c0b0f0e0e0d0e0d0d0c05000605040305040403050400000000) (.leaf 0xd0c0c0b0c0b000a0e0d0d0c0d0c0c0b08090708070806070504060500000000)))
def seed (x : ℕ) := decide (x < 2^4 ∨ x % 2^4 = 0) || paid.contains x
private theorem block0 : checkBlock (verify 7 3 seed times.get) 7 0 = true := by decide +kernel
private theorem cert : checkBlock (verify 7 3 seed times.get) 7 0 = true := block0
theorem fills : OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube.Percolates
    (OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube.hypercube 7) 3
    {v | ∃ x < 2^7, bits 7 x = v ∧ seed x = true} :=
  percolates_of_certificate (fun x hx hs => ⟨x,hx,rfl,hs⟩) cert
end Hypercube.PrescribedFace.Cross3_3_4

namespace Hypercube.PrescribedFace.Cross3_3_5
open Marked
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def paid : List ℕ := [103, 114, 187, 204, 212]
private def times : Table := (.fork (.fork (.fork (.leaf 0x1106120006050500100711000504040010051100050404000f06100000000000) (.leaf 0x120b130a05000001110c120b04030302110a120904030302100b110a00000000)) (.fork (.leaf 0x121313141314141511121213121313140f001007060507060e070f0800000000) (.leaf 0x1314141514151516121313141314141510091108070608070f0a100900000000))) (.fork (.fork (.leaf 0x121313141314141511121213121313140f0c100b0c0b0b0a0e0d0f0c00000000) (.leaf 0x13141415141515161213131413141415100b110a0b0a0a090f0c100b00000000)) (.fork (.leaf 0x131414151415151600131314131414150e0b0f0a0b0a0a090d0c0e0b00000000) (.leaf 0x141515161516161713141415141515160f0a10000a0909080e0b0f0a00000000))))
def seed (x : ℕ) := decide (x < 2^5 ∨ x % 2^5 = 0) || paid.contains x
private theorem block0 : checkBlock (verify 8 3 seed times.get) 8 0 = true := by decide +kernel
private theorem cert : checkBlock (verify 8 3 seed times.get) 8 0 = true := block0
theorem fills : OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube.Percolates
    (OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube.hypercube 8) 3
    {v | ∃ x < 2^8, bits 8 x = v ∧ seed x = true} :=
  percolates_of_certificate (fun x hx hs => ⟨x,hx,rfl,hs⟩) cert
end Hypercube.PrescribedFace.Cross3_3_5
