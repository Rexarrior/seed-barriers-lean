import Hypercube.SmallTimeCertificate
import Hypercube.SyncBounds
import Hypercube.Rank

/-! Explicit, minimum-cardinality localized percolators in the small odd cubes.
The synchronous times below are the times of these particular witnesses. -/
namespace Hypercube.Time

open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube
open SmallCertificate (Word pack realization rounds fullMask support)

private theorem time_of_rounds {d : ℕ} (o : Vertex d) {B n : ℕ} (x : Word d)
    (hFull : rounds d B (n + 1) = fullMask d)
    (hPrev : (rounds d B n).testBit x.val = false) :
    time (realization o B) = (n + 1 : ℕ) := by
  refine le_antisymm (time_le (SmallCertificate.full_of_rounds o hFull)) ?_
  unfold time
  refine le_iInf fun k => le_iInf fun hk => ?_
  have h : n + 1 ≤ k := by
    by_contra! hEarly
    apply SmallCertificate.not_full_of_bit o x hPrev
    apply Set.eq_univ_of_univ_subset
    simpa only [hk] using iter_mono_time (G := hypercube d)
      (A := realization o B) (r := 4) k n (by omega)
  exact_mod_cast h

private theorem minimum_of_full {d : ℕ} {A : Set (Vertex d)} {n : ℕ}
    (hFull : infectIter (hypercube d) 4 A n = Set.univ)
    (hSize : A.ncard = (d * (d ^ 2 + 3 * d + 14) + 23) / 24 + 1) :
    A.ncard = m (hypercube d) 4 := by
  apply le_antisymm
  · rw [hSize]
    exact rank_lower d
  · exact minimum_le (fun x => ⟨n, hFull ▸ Set.mem_univ x⟩)

private theorem radius_of_all {d R : ℕ} (o : Vertex d) (L : List (Word d))
    (h : L.all (fun x => decide ((support x).card ≤ R)) = true) :
    ∀ x ∈ realization o (pack L), dist x o ≤ R :=
  SmallCertificate.radius_pack o L (fun x hx => of_decide_eq_true (List.all_eq_true.mp h x hx))

/-- Seed addresses relative to the centre, from the Q7 finite certificate. -/
private def sevenSeeds : List (Word 7) :=
  [2, 7, 11, 13, 21, 25, 26, 38, 42, 44, 55, 56, 59, 67,
   79, 81, 82, 84, 93, 98, 100, 103, 105, 110, 115, 124]

def sevenWitness (o : Vertex 7) : Set (Vertex 7) :=
  realization o (pack sevenSeeds)

set_option maxRecDepth 8192 in
theorem seven_witness_card (o : Vertex 7) : (sevenWitness o).ncard = 26 :=
  SmallCertificate.card_pack o sevenSeeds (by decide +kernel)

set_option maxRecDepth 8192 in
theorem seven_witness_radius (o : Vertex 7) :
    ∀ x ∈ sevenWitness o, dist x o ≤ 5 :=
  radius_of_all o sevenSeeds (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seven_checked_full :
    rounds 7 (pack sevenSeeds) 23 = fullMask 7 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seven_checked_previous :
    (rounds 7 (pack sevenSeeds) 22).testBit 0 = false := by
  decide +kernel

theorem seven_witness_full (o : Vertex 7) :
    infectIter (hypercube 7) 4 (sevenWitness o) 23 = Set.univ :=
  SmallCertificate.full_of_rounds o seven_checked_full

theorem seven_witness_minimum (o : Vertex 7) :
    (sevenWitness o).ncard = m (hypercube 7) 4 :=
  minimum_of_full (seven_witness_full o) ((seven_witness_card o).trans (by decide))

theorem seven_witness_time (o : Vertex 7) : time (sevenWitness o) = 23 :=
  time_of_rounds o (0 : Word 7) seven_checked_full seven_checked_previous

theorem seven_tR_le (o : Vertex 7) {R : ℕ} (hR : 5 ≤ R) : tR 7 R o ≤ 23 := by
  rw [← seven_witness_time o]
  exact tR_le (seven_witness_minimum o) (fun x hx => (seven_witness_radius o x hx).trans hR)

/-- Seed addresses relative to the centre, from the radius-eight audit. -/
private def nineSeeds : List (Word 9) :=
  [6, 9, 12, 15, 18, 21, 27, 33, 36, 39, 42, 45, 48, 51,
   54, 60, 63, 74, 105, 159, 192, 204, 216, 222, 225, 226, 232, 235,
   238, 252, 291, 331, 333, 340, 350, 352, 357, 362, 364, 377, 385, 391,
   395, 398, 433, 449, 473]

def nineWitness (o : Vertex 9) : Set (Vertex 9) :=
  realization o (pack nineSeeds)

set_option maxRecDepth 8192 in
theorem nine_witness_card (o : Vertex 9) : (nineWitness o).ncard = 47 :=
  SmallCertificate.card_pack o nineSeeds (by decide +kernel)

set_option maxRecDepth 8192 in
theorem nine_witness_radius (o : Vertex 9) :
    ∀ x ∈ nineWitness o, dist x o ≤ 6 :=
  radius_of_all o nineSeeds (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem nine_checked_full :
    rounds 9 (pack nineSeeds) 40 = fullMask 9 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem nine_checked_previous :
    (rounds 9 (pack nineSeeds) 39).testBit 430 = false := by
  decide +kernel

theorem nine_witness_full (o : Vertex 9) :
    infectIter (hypercube 9) 4 (nineWitness o) 40 = Set.univ :=
  SmallCertificate.full_of_rounds o nine_checked_full

theorem nine_witness_minimum (o : Vertex 9) :
    (nineWitness o).ncard = m (hypercube 9) 4 :=
  minimum_of_full (nine_witness_full o) ((nine_witness_card o).trans (by decide))

theorem nine_witness_time (o : Vertex 9) : time (nineWitness o) = 40 :=
  time_of_rounds o (430 : Word 9) nine_checked_full nine_checked_previous

theorem nine_tR_le (o : Vertex 9) {R : ℕ} (hR : 6 ≤ R) : tR 9 R o ≤ 40 := by
  rw [← nine_witness_time o]
  exact tR_le (nine_witness_minimum o) (fun x hx => (nine_witness_radius o x hx).trans hR)

/-- The Q11 addresses in the journal's original coordinates. -/
def elevenJournalSeeds : List (Word 11) :=
  [3, 9, 30, 33, 43, 48, 51, 58, 63, 65, 72, 77, 78, 90,
   98, 113, 133, 139, 153, 156, 184, 198, 202, 215, 219, 221, 225, 231,
   235, 237, 238, 246, 249, 250, 384, 499, 614, 775, 777, 785, 786, 858,
   874, 899, 912, 922, 1146, 1290, 1304, 1330, 1346, 1360, 1370, 1377, 1383, 1386,
   1395, 1424, 1434, 1479, 1491, 1519, 1522, 1539, 1546, 1560, 1565, 1586, 1626, 1639,
   1654, 1702, 1722, 1811, 1874, 1909, 1938, 1990]

/-- Word 211 in the journal's original coordinates. -/
def elevenJournalCenter : Vertex 11 := bits 11 211

private def elevenSeeds : List (Word 11) :=
  elevenJournalSeeds.map (fun x => ⟨x.val ^^^ 211,
    Nat.xor_lt_two_pow x.isLt (by decide : 211 < 2 ^ 11)⟩)

def elevenWitness (o : Vertex 11) : Set (Vertex 11) :=
  realization o (pack elevenSeeds)

/-- Placing the translated Q11 witness at 211 recovers the original journal list. -/
theorem eleven_witness_eq_journal :
    elevenWitness elevenJournalCenter =
      (fun x : Word 11 => bits 11 x.val) '' (elevenJournalSeeds.toFinset : Set (Word 11)) := by
  rw [elevenWitness, SmallCertificate.realization_pack]
  let translate (x : Word 11) : Word 11 := ⟨x.val ^^^ 211,
    Nat.xor_lt_two_pow x.isLt (by decide : 211 < 2 ^ 11)⟩
  have undo (x : Word 11) :
      SmallCertificate.decode elevenJournalCenter (translate x) = bits 11 x.val := by
    funext i
    simp [SmallCertificate.decode, elevenJournalCenter, translate, bits, Nat.testBit_xor]
  ext v
  simp only [elevenSeeds, Set.mem_image, Finset.mem_coe, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, hv⟩
    exact ⟨x, hx, (undo x).symm.trans hv⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨translate x, ⟨x, hx, rfl⟩, undo x⟩

private def elevenFarAt (v : ℕ) : Bool :=
  elevenJournalSeeds.any (fun x => decide (7 ≤ dist (bits 11 x.val) (bits 11 v)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem eleven_far_checked : Marked.checkBlock elevenFarAt 11 0 = true := by
  decide +kernel

/-- Each centre is at distance at least seven from a seed of the journal witness. -/
theorem eleven_journal_radius_lower (o : Vertex 11) :
    ∃ x ∈ elevenWitness elevenJournalCenter, 7 ≤ dist x o := by
  obtain ⟨v, rfl⟩ := bits_surj 11 o
  have h := Marked.block_sound eleven_far_checked v.val (Nat.zero_le _) v.isLt
  unfold elevenFarAt at h
  obtain ⟨x, hx, hd⟩ := List.any_eq_true.mp h
  rw [eleven_witness_eq_journal]
  exact ⟨bits 11 x.val, ⟨x, by simpa using hx, rfl⟩, of_decide_eq_true hd⟩

set_option maxRecDepth 8192 in
theorem eleven_witness_card (o : Vertex 11) : (elevenWitness o).ncard = 78 :=
  SmallCertificate.card_pack o elevenSeeds (by decide +kernel)

set_option maxRecDepth 8192 in
theorem eleven_witness_radius (o : Vertex 11) :
    ∀ x ∈ elevenWitness o, dist x o ≤ 7 :=
  radius_of_all o elevenSeeds (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem eleven_checked_full :
    rounds 11 (pack elevenSeeds) 77 = fullMask 11 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem eleven_checked_previous :
    (rounds 11 (pack elevenSeeds) 76).testBit 571 = false := by
  decide +kernel

theorem eleven_witness_full (o : Vertex 11) :
    infectIter (hypercube 11) 4 (elevenWitness o) 77 = Set.univ :=
  SmallCertificate.full_of_rounds o eleven_checked_full

theorem eleven_witness_minimum (o : Vertex 11) :
    (elevenWitness o).ncard = m (hypercube 11) 4 :=
  minimum_of_full (eleven_witness_full o) ((eleven_witness_card o).trans (by decide))

theorem eleven_witness_time (o : Vertex 11) : time (elevenWitness o) = 77 :=
  time_of_rounds o (571 : Word 11) eleven_checked_full eleven_checked_previous

theorem eleven_tR_le (o : Vertex 11) {R : ℕ} (hR : 7 ≤ R) : tR 11 R o ≤ 77 := by
  rw [← eleven_witness_time o]
  exact tR_le (eleven_witness_minimum o) (fun x hx => (eleven_witness_radius o x hx).trans hR)

/-- Seed addresses relative to the centre, from the radius-eight audit. -/
private def thirteenSeeds : List (Word 13) :=
  [3, 4, 10, 18, 23, 24, 29, 30, 33, 34, 39, 45, 46, 48,
   53, 54, 59, 60, 192, 195, 204, 240, 384, 387, 396, 432, 576, 579,
   588, 591, 596, 602, 609, 622, 624, 627, 640, 643, 652, 655, 660, 666,
   673, 686, 688, 691, 768, 771, 780, 783, 788, 794, 801, 814, 816, 819,
   960, 963, 972, 1008, 1496, 1886, 2365, 3082, 3112, 3144, 3177, 3180, 3232, 3258,
   3306, 3314, 3383, 3448, 3512, 3560, 3568, 3764, 3944, 4198, 5156, 5160, 5175, 5180,
   5192, 5230, 5240, 5258, 5306, 5332, 5352, 5432, 5488, 5554, 5576, 5600, 5620, 5624,
   5653, 5681, 5749, 5941, 6177, 6180, 6189, 6232, 6240, 6250, 6269, 6370, 6375, 6534,
   6717, 6743, 6764, 6776, 6965, 7298, 7370, 7408, 7650, 7857]

def thirteenWitness (o : Vertex 13) : Set (Vertex 13) :=
  realization o (pack thirteenSeeds)

set_option maxRecDepth 8192 in
theorem thirteen_witness_card (o : Vertex 13) : (thirteenWitness o).ncard = 122 :=
  SmallCertificate.card_pack o thirteenSeeds (by decide +kernel)

set_option maxRecDepth 8192 in
theorem thirteen_witness_radius (o : Vertex 13) :
    ∀ x ∈ thirteenWitness o, dist x o ≤ 8 :=
  radius_of_all o thirteenSeeds (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem thirteen_checked_full :
    rounds 13 (pack thirteenSeeds) 187 = fullMask 13 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem thirteen_checked_previous :
    (rounds 13 (pack thirteenSeeds) 186).testBit 3978 = false := by
  decide +kernel

theorem thirteen_witness_full (o : Vertex 13) :
    infectIter (hypercube 13) 4 (thirteenWitness o) 187 = Set.univ :=
  SmallCertificate.full_of_rounds o thirteen_checked_full

theorem thirteen_witness_minimum (o : Vertex 13) :
    (thirteenWitness o).ncard = m (hypercube 13) 4 :=
  minimum_of_full (thirteen_witness_full o) ((thirteen_witness_card o).trans (by decide))

theorem thirteen_witness_time (o : Vertex 13) : time (thirteenWitness o) = 187 :=
  time_of_rounds o (3978 : Word 13) thirteen_checked_full thirteen_checked_previous

theorem thirteen_tR_le (o : Vertex 13) {R : ℕ} (hR : 8 ≤ R) : tR 13 R o ≤ 187 := by
  rw [← thirteen_witness_time o]
  exact tR_le (thirteen_witness_minimum o) (fun x hx => (thirteen_witness_radius o x hx).trans hR)

/-- Seed addresses relative to the centre, from the radius-eight audit. -/
private def fifteenSeeds : List (Word 15) :=
  [0, 17, 144, 216, 312, 407, 688, 946, 1025, 1046, 1050, 1074, 1077, 1112,
   1137, 1197, 1200, 1216, 1226, 1298, 1303, 1331, 1360, 1424, 1616, 1627, 1655, 1682,
   1808, 1880, 2049, 2052, 2066, 2069, 2073, 2106, 2136, 2160, 2196, 2216, 2233, 2354,
   2364, 2384, 2420, 2449, 2580, 2584, 2643, 2674, 2680, 2689, 2835, 2914, 2965, 3074,
   3084, 3088, 3108, 3112, 3155, 3204, 3219, 3225, 3249, 3284, 3312, 3333, 3336, 3350,
   3357, 3384, 3390, 3409, 3484, 3585, 3610, 3616, 3634, 3640, 3648, 3651, 3654, 3668,
   3694, 3721, 3724, 3728, 3739, 3766, 3801, 3852, 3858, 3870, 3936, 3992, 4036, 4352,
   4608, 8976, 12291, 12293, 12297, 12304, 12365, 12384, 12431, 12448, 13056, 13059, 13061, 13065,
   13152, 13216, 13331, 13333, 13337, 13424, 13488, 13568, 13824, 14368, 14468, 14502, 14531, 15136,
   15408, 18176, 20480, 20483, 20485, 20489, 20546, 20557, 20558, 20576, 20579, 20581, 20612, 20640,
   20672, 20675, 20752, 21520, 21760, 22288, 22530, 22560, 22764, 24579, 24581, 24585, 24586, 24592,
   24622, 24672, 24679, 24736, 25347, 25349, 25353, 25440, 25504, 25619, 25621, 25625, 25712, 25776,
   25856, 26384, 26635, 26656, 26662, 26724, 27424, 27696, 28672, 29200, 29456]

def fifteenWitness (o : Vertex 15) : Set (Vertex 15) :=
  realization o (pack fifteenSeeds)

set_option maxRecDepth 8192 in
theorem fifteen_witness_card (o : Vertex 15) : (fifteenWitness o).ncard = 179 :=
  SmallCertificate.card_pack o fifteenSeeds (by decide +kernel)

set_option maxRecDepth 8192 in
theorem fifteen_witness_radius (o : Vertex 15) :
    ∀ x ∈ fifteenWitness o, dist x o ≤ 8 :=
  radius_of_all o fifteenSeeds (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem fifteen_checked_full :
    rounds 15 (pack fifteenSeeds) 141 = fullMask 15 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem fifteen_checked_previous :
    (rounds 15 (pack fifteenSeeds) 140).testBit 16187 = false := by
  decide +kernel

theorem fifteen_witness_full (o : Vertex 15) :
    infectIter (hypercube 15) 4 (fifteenWitness o) 141 = Set.univ :=
  SmallCertificate.full_of_rounds o fifteen_checked_full

theorem fifteen_witness_minimum (o : Vertex 15) :
    (fifteenWitness o).ncard = m (hypercube 15) 4 :=
  minimum_of_full (fifteen_witness_full o) ((fifteen_witness_card o).trans (by decide))

theorem fifteen_witness_time (o : Vertex 15) : time (fifteenWitness o) = 141 :=
  time_of_rounds o (16187 : Word 15) fifteen_checked_full fifteen_checked_previous

theorem fifteen_tR_le (o : Vertex 15) {R : ℕ} (hR : 8 ≤ R) : tR 15 R o ≤ 141 := by
  rw [← fifteen_witness_time o]
  exact tR_le (fifteen_witness_minimum o) (fun x hx => (fifteen_witness_radius o x hx).trans hR)

end Hypercube.Time
