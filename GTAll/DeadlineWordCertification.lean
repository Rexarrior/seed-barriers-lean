import GTAll.DeadlineWordTails
import GTAll.DeadlineNumericalQueue
import GTAll.DeadlineProfileBridge

namespace GTAll.Service
open Finset MeasureTheory GTAll.Quenched GTAll.Marks GTAll.Revealment
open Classical
variable {V C : Type*} [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C]

/-- Outside the three deterministic-rank exceptions the iid rectangle satisfies
the short-horizon queue and upper-mass test. Profile and seed bounds give explicit
budget terms; no bound on the failure probability is an assumption. -/
theorem certify_deadline_word (M : Model V C) (order : List (C × V)) (u R cap : ℕ) (p : ℝ)
    (hp : 0≤p) (h1 : p≤1) (ρ : ℕ → ℝ) (k₀ a t b e s : ℝ)
    (w : PhysicalCell V u (Fintype.card V) → Bool) :
    let z (c : C) := (members M c).card
    let n := Fintype.card V
    let seeded := (initial order (∅ : Finset C)).seen
    let L₂ := M.slow.filter (fun v => M.threshold v=2)
    let L₃ := M.slow.filter (fun v => M.threshold v≠2)
    let N := ((L₂ \ M.seed).card:ℝ)
    let K := (L₂.card:ℝ)
    let B (L : Finset V) (r : ℕ) := ((bornOutside L M.seed M.threshold n (wordMarks w) r).card:ℝ)
    let ψ (h : ℕ) := k₀+K*p^2*(ρ h)^2/2-h
    (∀ h≤u,|(ordinaryMass z seeded u (wordColumns M w) h:ℝ)-expectedMass M seeded p h|≤t) →
    (∀ r≤R,|B L₂ r-N*twoBirth p r|≤b) → (∀ r≤R,B L₃ r≤b) →
    (∀ h≤u,|(h:ℝ)+expectedMass M seeded p h-ρ h|≤e) →
    |((M.slow∩M.seed).card:ℝ)-k₀|≤s → (∀ h≤u,0≤ρ h ∧ ρ h+(t+e)≤R) →
    ρ u+(t+e)≤cap →
    s+2*b+N*((p*R)^3/3+p^2*R/2)+(K-N)*p^2*(R:ℝ)^2/2+K*p^2*R*(t+e)≤a →
    wordRankTest M order u u cap ψ a w := by
  let z (c : C) := (members M c).card
  let n := Fintype.card V
  let seeded := (initial order (∅ : Finset C)).seen
  let L₂ := M.slow.filter (fun v => M.threshold v=2)
  let L₃ := M.slow.filter (fun v => M.threshold v≠2)
  let N := ((L₂ \ M.seed).card:ℝ)
  let K := (L₂.card:ℝ)
  let B (L : Finset V) (r : ℕ) := ((bornOutside L M.seed M.threshold n (wordMarks w) r).card:ℝ)
  let X (h : ℕ) := ordinaryMass z seeded u (wordColumns M w) h
  let r (h : ℕ) := h+X h
  dsimp only
  intro col two high prof seed range capU budget
  have dist (h : ℕ) (hu : h≤u) : |(r h:ℝ)-ρ h|≤t+e := by
    have v := abs_add_le ((X h:ℝ)-expectedMass M seeded p h) ((h:ℝ)+expectedMass M seeded p h-ρ h)
    have id : (r h:ℝ)-ρ h=((X h:ℝ)-expectedMass M seeded p h)+((h:ℝ)+expectedMass M seeded p h-ρ h) := by
      dsimp only [r]; push_cast; ring
    rw [id]; exact v.trans (add_le_add (col h hu) (prof h hu))
  have positive : 0≤t+e := (abs_nonneg _).trans (dist u le_rfl)
  have rMax (h) (hu : h≤u) : r h≤R := by
    have d := (abs_le.mp (dist h hu)).2
    have x := (range h hu).2
    exact_mod_cast (show (r h:ℝ)≤R by linarith)
  constructor
  · have d := (abs_le.mp (dist u le_rfl)).2
    exact_mod_cast (show (r u:ℝ)≤(cap:ℝ) by linarith)
  · intro h hu
    have split := birth_split_classes M.slow M.seed M.threshold n (wordMarks w) (r h)
    have expr : (hybridQueue M.slow M.seed M.threshold z seeded n u (wordColumns M w) (wordMarks w) h:ℝ)=
        ((M.slow∩M.seed).card:ℝ)+B L₂ (r h)+B L₃ (r h)-h := by
      unfold hybridQueue
      change (((((M.slow∩M.seed).card:ℤ)+(bornOutside M.slow M.seed M.threshold n (wordMarks w) (r h)).card-h):ℤ):ℝ)=_
      rw [split]; push_cast; dsimp only [B,L₂,L₃]; ring
    rw [expr]
    have mn : N≤K := by dsimp only [N,K]; exact_mod_cast (card_le_card (sdiff_subset : L₂ \ M.seed ⊆ L₂))
    have rh := rMax h hu.le
    have ρR := (range h hu.le).2
    exact (numerical_deadline_queue hp h1 (Nat.cast_nonneg _) mn (r h) (by exact_mod_cast rh)
      (range h hu.le).1 (by linarith) (dist h hu.le) (two _ rh) (Nat.cast_nonneg _) (high _ rh) seed).trans budget

end GTAll.Service
