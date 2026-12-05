import GTAll.QueueOriginalModulus

namespace GTAll.Service
open Finset MeasureTheory GTAll.Quenched GTAll.Marks GTAll.Revealment GTAll.Path
open Classical
variable {V C : Type*} [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C]

/-- The physical centered column process is identically zero at its initial rank
for each individual word and seed sample. -/
theorem original_column_zero (M : Model V C) (seeded : Finset C) (f : ℕ) (p : ℝ)
    (U : ∀ c : C,Bits (Fin f × Fin (members M c).card)) :
    (ordinaryMass (fun c => (members M c).card) seeded f U 0:ℝ)-expectedMass M seeded p 0=0 := by
  have first (c : C) : ¬columnTime f (members M c).card (U c)≤0 :=
    not_le_of_gt ((column_no_hit_iff f _ 0 (Nat.zero_le _) _).mpr (fun i => Fin.elim0 i))
  simp [ordinaryMass,expectedMass,first]

/-- Unrestricted expected squared running maximum of the actual centered
ordinary mass at fixed clocks and seeds through the terminal early rank. -/
theorem original_centered_column_square (M : Model V C) (g : Geometry M) (pos : ∀ v∈M.slow,0<M.threshold v)
    (order : List (C × V)) (uniq : (order.map Prod.snd).Nodup)
    (fixed : ∀ a∈order,M.component a.2=some a.1) (f : ℕ) {p : ℝ} (hp : 0<p) (h1 : p<1) :
    let n := Fintype.card V
    let s := initial order ∅
    let D := randomEdges M.slow
    let I := PhysicalCell V f n
    let P := Measure.pi (fun _ : ↥D ⊕ I => coin p h1.le)
    let z (c : C) := (members M c).card
    let U (x : (↥D ⊕ I) → Bool) := wordColumns M (physicalWord M (liftFree D (fun e => x (.inl e))) f n s (fun i => x (.inr i)))
    let Z x h := (ordinaryMass z s.seen f (U x) h:ℝ)-expectedMass M s.seen p h
    (∫ x,(running (Z x) f)^2 ∂P)≤16*p*f*∑ c : C,(z c:ℝ)^3 := by
  have h := original_physical_modulus M g pos order uniq fixed f 0 f (by omega) hp h1
  simpa only [Nat.zero_add,original_column_zero,sub_zero] using h

end GTAll.Service
