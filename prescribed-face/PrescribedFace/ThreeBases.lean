import PrescribedFace.Certificate

namespace Hypercube.PrescribedFace.Base3_0_2
open Marked
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def paid : List ℕ := [1, 2, 3]
private def times : Table := (.leaf 0x0)
private theorem block0 : checkBlock (verify 2 3 (markedSeed 0 paid) times.get) 2 0 = true := by decide +kernel
private theorem cert : checkBlock (verify 2 3 (markedSeed 0 paid) times.get) 2 0 = true := block0
theorem works : Works 3 0 2 (paidSet 0 2 paid) :=
  works_of_certificate (by decide) cert
theorem upper : H 3 0 2 ≤ 3 := certified_upper (p := paid) (n := 0) (k := 2) (by decide) cert
end Hypercube.PrescribedFace.Base3_0_2

namespace Hypercube.PrescribedFace.Base3_0_3
open Marked
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def paid : List ℕ := [3, 5, 6]
private def times : Table := (.leaf 0x100000100010100)
private theorem block0 : checkBlock (verify 3 3 (markedSeed 0 paid) times.get) 3 0 = true := by decide +kernel
private theorem cert : checkBlock (verify 3 3 (markedSeed 0 paid) times.get) 3 0 = true := block0
theorem works : Works 3 0 3 (paidSet 0 3 paid) :=
  works_of_certificate (by decide) cert
theorem upper : H 3 0 3 ≤ 3 := certified_upper (p := paid) (n := 0) (k := 3) (by decide) cert
end Hypercube.PrescribedFace.Base3_0_3

namespace Hypercube.PrescribedFace.Base3_0_4
open Marked
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def paid : List ℕ := [3, 5, 10, 12, 15]
private def times : Table := (.leaf 0x10100010002010102000100010100)
private theorem block0 : checkBlock (verify 4 3 (markedSeed 0 paid) times.get) 4 0 = true := by decide +kernel
private theorem cert : checkBlock (verify 4 3 (markedSeed 0 paid) times.get) 4 0 = true := block0
theorem works : Works 3 0 4 (paidSet 0 4 paid) :=
  works_of_certificate (by decide) cert
theorem upper : H 3 0 4 ≤ 5 := certified_upper (p := paid) (n := 0) (k := 4) (by decide) cert
end Hypercube.PrescribedFace.Base3_0_4

namespace Hypercube.PrescribedFace.Base3_0_5
open Marked
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def paid : List ℕ := [5, 14, 15, 18, 20, 27, 29]
private def times : Table := (.leaf 0x104000300050706060501000700080100000102090808070706000108070900)
private theorem block0 : checkBlock (verify 5 3 (markedSeed 0 paid) times.get) 5 0 = true := by decide +kernel
private theorem cert : checkBlock (verify 5 3 (markedSeed 0 paid) times.get) 5 0 = true := block0
theorem works : Works 3 0 5 (paidSet 0 5 paid) :=
  works_of_certificate (by decide) cert
theorem upper : H 3 0 5 ≤ 7 := certified_upper (p := paid) (n := 0) (k := 5) (by decide) cert
end Hypercube.PrescribedFace.Base3_0_5

namespace Hypercube.PrescribedFace.Base3_1_2
open Marked
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def paid : List ℕ := [2, 4, 7]
private def times : Table := (.leaf 0x1010001000000)
private theorem block0 : checkBlock (verify 3 3 (markedSeed 1 paid) times.get) 3 0 = true := by decide +kernel
private theorem cert : checkBlock (verify 3 3 (markedSeed 1 paid) times.get) 3 0 = true := block0
theorem works : Works 3 1 2 (paidSet 1 2 paid) :=
  works_of_certificate (by decide) cert
theorem upper : H 3 1 2 ≤ 3 := certified_upper (p := paid) (n := 1) (k := 2) (by decide) cert
end Hypercube.PrescribedFace.Base3_1_2

namespace Hypercube.PrescribedFace.Base3_1_3
open Marked
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def paid : List ℕ := [2, 4, 11, 13, 14]
private def times : Table := (.leaf 0x1000001000101020201010001000000)
private theorem block0 : checkBlock (verify 4 3 (markedSeed 1 paid) times.get) 4 0 = true := by decide +kernel
private theorem cert : checkBlock (verify 4 3 (markedSeed 1 paid) times.get) 4 0 = true := block0
theorem works : Works 3 1 3 (paidSet 1 3 paid) :=
  works_of_certificate (by decide) cert
theorem upper : H 3 1 3 ≤ 5 := certified_upper (p := paid) (n := 1) (k := 3) (by decide) cert
end Hypercube.PrescribedFace.Base3_1_3

namespace Hypercube.PrescribedFace.Base3_1_4
open Marked
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def paid : List ℕ := [7, 12, 18, 21, 25, 31]
private def times : Table := (.leaf 0x5010403060005010400030200010203060200040503040005010203040000)
private theorem block0 : checkBlock (verify 5 3 (markedSeed 1 paid) times.get) 5 0 = true := by decide +kernel
private theorem cert : checkBlock (verify 5 3 (markedSeed 1 paid) times.get) 5 0 = true := block0
theorem works : Works 3 1 4 (paidSet 1 4 paid) :=
  works_of_certificate (by decide) cert
theorem upper : H 3 1 4 ≤ 6 := certified_upper (p := paid) (n := 1) (k := 4) (by decide) cert
end Hypercube.PrescribedFace.Base3_1_4

namespace Hypercube.PrescribedFace.Base3_1_5
open Marked
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def paid : List ℕ := [13, 16, 26, 28, 33, 34, 51, 54, 61]
private def times : Table := (.fork (.leaf 0x9080807000901020a0909080b0a00010a0000010b0a02000b0808070c0b0300) (.leaf 0xa0007060b0a00030b0808070c0b01000b0106050c0b05040c0007060d0c0400))
private theorem block0 : checkBlock (verify 6 3 (markedSeed 1 paid) times.get) 6 0 = true := by decide +kernel
private theorem cert : checkBlock (verify 6 3 (markedSeed 1 paid) times.get) 6 0 = true := block0
theorem works : Works 3 1 5 (paidSet 1 5 paid) :=
  works_of_certificate (by decide) cert
theorem upper : H 3 1 5 ≤ 9 := certified_upper (p := paid) (n := 1) (k := 5) (by decide) cert
end Hypercube.PrescribedFace.Base3_1_5

namespace Hypercube.PrescribedFace.Base3_1_6
open Marked
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def paid : List ℕ := [10, 34, 37, 56, 70, 75, 93, 94, 99, 110, 119]
private def times : Table := (.fork (.fork (.leaf 0x101111120f1010110f1210130e0f0f10110012130a090908121313140b0a0a00) (.leaf 0xb120c130005050400130b14010200031213131409060800131414150a000901)) (.fork (.leaf 0xf1210130e0f0f1000130f140d0e0e0f121313140b0a0007131414150c0b0900) (.leaf 0xa1300140706060009140a150800070413141415080707061415151609060805)))
private theorem block0 : checkBlock (verify 7 3 (markedSeed 1 paid) times.get) 7 0 = true := by decide +kernel
private theorem cert : checkBlock (verify 7 3 (markedSeed 1 paid) times.get) 7 0 = true := block0
theorem works : Works 3 1 6 (paidSet 1 6 paid) :=
  works_of_certificate (by decide) cert
theorem upper : H 3 1 6 ≤ 11 := certified_upper (p := paid) (n := 1) (k := 6) (by decide) cert
end Hypercube.PrescribedFace.Base3_1_6

namespace Hypercube.PrescribedFace.Base3_2_2
open Marked
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def paid : List ℕ := [5, 11, 12, 14]
private def times : Table := (.leaf 0x4000400000103020302000100000000)
private theorem block0 : checkBlock (verify 4 3 (markedSeed 2 paid) times.get) 4 0 = true := by decide +kernel
private theorem cert : checkBlock (verify 4 3 (markedSeed 2 paid) times.get) 4 0 = true := block0
theorem works : Works 3 2 2 (paidSet 2 2 paid) :=
  works_of_certificate (by decide) cert
theorem upper : H 3 2 2 ≤ 4 := certified_upper (p := paid) (n := 2) (k := 2) (by decide) cert
end Hypercube.PrescribedFace.Base3_2_2

namespace Hypercube.PrescribedFace.Base3_2_4
open Marked
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def paid : List ℕ := [7, 21, 28, 31, 38, 43, 51, 56]
private def times : Table := (.fork (.leaf 0x809070005080607090a08090009020805000605040305040a0b090a01020000) (.leaf 0x90a0809030900080a0b000a020a01090001070601000203090a080900010000))
private theorem block0 : checkBlock (verify 6 3 (markedSeed 2 paid) times.get) 6 0 = true := by decide +kernel
private theorem cert : checkBlock (verify 6 3 (markedSeed 2 paid) times.get) 6 0 = true := block0
theorem works : Works 3 2 4 (paidSet 2 4 paid) :=
  works_of_certificate (by decide) cert
theorem upper : H 3 2 4 ≤ 8 := certified_upper (p := paid) (n := 2) (k := 4) (by decide) cert
end Hypercube.PrescribedFace.Base3_2_4

namespace Hypercube.PrescribedFace.Base3_2_5
open Marked
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def paid : List ℕ := [26, 28, 48, 70, 81, 93, 97, 98, 109, 117]
private def times : Table := (.fork (.fork (.leaf 0x8090504090a04030708060508090302090a08000a0b090400070706090a0800) (.leaf 0xb0a0a090c0b05000a0909080b0a00010c0b0b080d0c0a050b000a070c0b0900)) (.fork (.leaf 0x10a0001000b010000090100030a02010a0b09060b0c0a05090a08070a0b0900) (.leaf 0xc0b0b0a0d0c04030b0a0a090c0b03020d0c0c090e0d0b060c0b0b080d0c0a00)))
private theorem block0 : checkBlock (verify 7 3 (markedSeed 2 paid) times.get) 7 0 = true := by decide +kernel
private theorem cert : checkBlock (verify 7 3 (markedSeed 2 paid) times.get) 7 0 = true := block0
theorem works : Works 3 2 5 (paidSet 2 5 paid) :=
  works_of_certificate (by decide) cert
theorem upper : H 3 2 5 ≤ 10 := certified_upper (p := paid) (n := 2) (k := 5) (by decide) cert
end Hypercube.PrescribedFace.Base3_2_5

namespace Hypercube.PrescribedFace.Base3_3_3
open Marked
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def paid : List ℕ := [24, 27, 40, 45, 50, 60]
private def times : Table := (.fork (.leaf 0x90008010a0b000a0a0109000b0c0a0b08030700090a08090702060100000000) (.leaf 0xa0709060b0c0a0b0b000a050c0d0b0c070600050a0b090a0603050400000000))
private theorem block0 : checkBlock (verify 6 3 (markedSeed 3 paid) times.get) 6 0 = true := by decide +kernel
private theorem cert : checkBlock (verify 6 3 (markedSeed 3 paid) times.get) 6 0 = true := block0
theorem works : Works 3 3 3 (paidSet 3 3 paid) :=
  works_of_certificate (by decide) cert
theorem upper : H 3 3 3 ≤ 6 := certified_upper (p := paid) (n := 3) (k := 3) (by decide) cert
end Hypercube.PrescribedFace.Base3_3_3
