import Hypercube.ExteriorBaseSpec
import Hypercube.ExteriorBasesQ10
import Hypercube.MarkedBases

/-! Concrete starting data for the paper's radius-eight exterior recursion. -/
namespace Hypercube.ExteriorSections

open MarkedFamily (Cube zeroCube BaseChecks basePaid buildBase decode decode_inj)

private def NearWords (n center : ℕ) (paid : List ℕ) : Prop :=
  ∀ word ∈ paid,
    Time.dist (Fin.append (decode n word).1 (decode n word).2)
      (Fin.append zeroCube (bits n center)) ≤ 8

private def withCenter {m q : ℕ} (F : MarkedFamily.Family (2*m))
    (words : List ℕ) (hpaid : F.paid = basePaid (2*m) words)
    (center : ℕ) (hmin : 4 ≤ 2*m) (hmax : 2*m ≤ 10)
    (hnear : NearWords (2*m) center words)
    (hweight : Time.dist (bits 4 center) zeroCube = q) : Base m q where
  toFamily := F
  width_ge := hmin
  width_le := hmax
  center := bits (2*m) center
  localized z x h := by
    change (z,x) ∈ F.paid at h
    rw [hpaid] at h
    obtain ⟨word, hword, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    simpa only [heq] using hnear word hword
  lowWeight := hweight

private def base10q2Family : MarkedFamily.Family 10 :=
  buildBase Marked.marked10q2 (by decide)
    ![1169,1266,2756,4984] (by unfold BaseChecks; decide +kernel)

private def base10q3Family : MarkedFamily.Family 10 :=
  buildBase Marked.marked10q3 (by decide)
    ![1169,1266,2756,4984] (by unfold BaseChecks; decide +kernel)

def base4q2 : Base 2 2 :=
  withCenter MarkedFamily.base4 Marked.paid4 rfl 3 (by decide) (by decide)
    (by unfold NearWords; decide +kernel) (by decide +kernel)

def base4q3 : Base 2 3 :=
  withCenter MarkedFamily.base4 Marked.paid4 rfl 7 (by decide) (by decide)
    (by unfold NearWords; decide +kernel) (by decide +kernel)

def base6q2 : Base 3 2 :=
  withCenter MarkedFamily.base6 Marked.paid6 rfl 19 (by decide) (by decide)
    (by unfold NearWords; decide +kernel) (by decide +kernel)

def base6q3 : Base 3 3 :=
  withCenter MarkedFamily.base6 Marked.paid6 rfl 27 (by decide) (by decide)
    (by unfold NearWords; decide +kernel) (by decide +kernel)

def base8q2 : Base 4 2 :=
  withCenter MarkedFamily.base8 Marked.paid8 rfl 25 (by decide) (by decide)
    (by unfold NearWords; decide +kernel) (by decide +kernel)

def base8q3 : Base 4 3 :=
  withCenter MarkedFamily.base8 Marked.paid8 rfl 91 (by decide) (by decide)
    (by unfold NearWords; decide +kernel) (by decide +kernel)

def base10q2 : Base 5 2 :=
  withCenter base10q2Family Marked.paid10q2 rfl 284 (by decide) (by decide)
    (by unfold NearWords; decide +kernel) (by decide +kernel)

def base10q3 : Base 5 3 :=
  withCenter base10q3Family Marked.paid10q3 rfl 669 (by decide) (by decide)
    (by unfold NearWords; decide +kernel) (by decide +kernel)

private theorem paid_card {n : ℕ} {words : List ℕ} (h : Marked.MarkedBase n words) :
    (basePaid n words).card = Budget.marked n := by
  have bounded := h.2.2.1
  have nodup : (words.map (decode n)).Nodup :=
    h.1.map_on (fun a ha b hb => decode_inj (bounded a ha).2 (bounded b hb).2)
  rw [basePaid, List.toFinset_card_of_nodup nodup, List.length_map]
  exact h.2.1

theorem base4q2_card : base4q2.paid.card = 19 := paid_card Marked.marked4
theorem base4q3_card : base4q3.paid.card = 19 := paid_card Marked.marked4
theorem base6q2_card : base6q2.paid.card = 30 := paid_card Marked.marked6
theorem base6q3_card : base6q3.paid.card = 30 := paid_card Marked.marked6
theorem base8q2_card : base8q2.paid.card = 44 := paid_card Marked.marked8
theorem base8q3_card : base8q3.paid.card = 44 := paid_card Marked.marked8
theorem base10q2_card : base10q2.paid.card = 62 := paid_card Marked.marked10q2
theorem base10q3_card : base10q3.paid.card = 62 := paid_card Marked.marked10q3

/-- Beyond the four marked directions, every base coordinate is used by the
centre or a mark. A recursion step supplies the common zero coordinates. -/
def Base.NoSpareZeros {m q : ℕ} (B : Base m q) : Prop :=
  ∀ j : Fin (2*m), 4 ≤ j.val → B.center j = true ∨ ∃ i : Fin 4, B.helper i j = true

theorem base4q2_noSpareZeros : base4q2.NoSpareZeros := by
  unfold Base.NoSpareZeros
  decide +kernel
theorem base4q3_noSpareZeros : base4q3.NoSpareZeros := by
  unfold Base.NoSpareZeros
  decide +kernel
theorem base6q2_noSpareZeros : base6q2.NoSpareZeros := by
  unfold Base.NoSpareZeros
  decide +kernel
theorem base6q3_noSpareZeros : base6q3.NoSpareZeros := by
  unfold Base.NoSpareZeros
  decide +kernel
theorem base8q2_noSpareZeros : base8q2.NoSpareZeros := by
  unfold Base.NoSpareZeros
  decide +kernel
theorem base8q3_noSpareZeros : base8q3.NoSpareZeros := by
  unfold Base.NoSpareZeros
  decide +kernel
theorem base10q2_noSpareZeros : base10q2.NoSpareZeros := by
  unfold Base.NoSpareZeros
  decide +kernel
theorem base10q3_noSpareZeros : base10q3.NoSpareZeros := by
  unfold Base.NoSpareZeros
  decide +kernel

end Hypercube.ExteriorSections
