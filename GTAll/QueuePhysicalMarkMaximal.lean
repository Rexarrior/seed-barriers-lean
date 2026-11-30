import GTAll.QueueMarkMaximal
import GTAll.DeadlinePhysicalRows

namespace GTAll.Service
open Finset MeasureTheory GTAll.Path GTAll.Quenched GTAll.Revealment
open Classical
variable {V C : Type*} [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C]

/-- Both early mark-count errors at deterministic total ranks in the original
one-copy completed process with frozen environment, seeds and numerical clocks.
These estimates can be used on a subsequent cap event without conditioning. -/
theorem original_mark_maximal (M : Model V C) (g : Geometry M) (pos : ∀ v∈M.slow,0<M.threshold v)
    (order : List (C × V)) (uniq : (order.map Prod.snd).Nodup)
    (fixed : ∀ a∈order,M.component a.2=some a.1) (f R : ℕ) (room : R≤Fintype.card V)
    (L₂ L₃ : Finset V) (two : ∀ v∈L₂ \ M.seed,M.threshold v=2)
    (three : ∀ v∈L₃ \ M.seed,3≤M.threshold v) {p : ℝ} (hp : 0<p) (h1 : p<1) :
    let n := Fintype.card V
    let s := initial order ∅
    let D := randomEdges M.slow
    let I := PhysicalCell V f n
    let P := Measure.pi (fun _ : ↥D ⊕ I => coin p h1.le)
    let marks (x : (↥D ⊕ I) → Bool) := wordMarks (physicalWord M (liftFree D (fun e => x (.inl e))) f n s (fun i => x (.inr i)))
    let B (L : Finset V) (x) (r : ℕ) := ((bornOutside L M.seed M.threshold n (marks x) r).card:ℝ)
    let N := ((L₂ \ M.seed).card:ℝ)
    (∫ x,(running (fun r => B L₂ x r-N*twoBirth p r) R)^2 ∂P)≤16*(N*(R.choose 2:ℝ)*p^2) ∧
      (∫ x,running (B L₃ x) R ∂P)≤((L₃ \ M.seed).card:ℝ)*(R.choose 3:ℝ)*p^3 := by
  let n := Fintype.card V
  let D := randomEdges M.slow
  let I := PhysicalCell V f n
  let P := Measure.pi (fun _ : ↥D ⊕ I => coin p h1.le)
  let s := initial order (∅ : Finset C)
  let marks (x : (↥D ⊕ I) → Bool) := wordMarks (physicalWord M (liftFree D (fun e => x (.inl e))) f n s (fun i => x (.inr i)))
  let Q := Measure.pi (fun _ : V => cube (fun _ : Fin n => p) (fun _ => ⟨hp,h1⟩))
  let B (L : Finset V) (x : V → Bits (Fin n)) (r : ℕ) := ((bornOutside L M.seed M.threshold n x r).card:ℝ)
  let N := ((L₂ \ M.seed).card:ℝ)
  let Z (x : V → Bits (Fin n)) := (running (fun r => B L₂ x r-N*twoBirth p r) R)^2
  have law : P.map marks=Q := (original_physical_row_laws M g pos f order uniq fixed (coin p h1.le)).2
  have transfer (X : (V → Bits (Fin n)) → ℝ) : (∫ x,X (marks x) ∂P)=∫ y,X y ∂Q := by
    rw [←integral_map (measurable_of_countable marks).aemeasurable (measurable_of_countable X).aestronglyMeasurable,law]
  have mono (x : V → Bits (Fin n)) (r : ℕ) : running (B L₃ x) r=B L₃ x r := by
    have nn (i : ℕ) : 0≤B L₃ x i := Nat.cast_nonneg _
    induction r with
    | zero => exact abs_of_nonneg (nn 0)
    | succ r ih =>
      have le : B L₃ x r≤B L₃ x (r+1) := by
        dsimp only [B]
        exact_mod_cast card_le_card (bornOutside_mono L₃ M.seed M.threshold n x (Nat.le_succ r))
      simp only [running,ih,abs_of_nonneg (nn _),max_eq_right le]
  constructor
  · change (∫ x,Z (marks x) ∂P)≤_
    rw [transfer Z]
    exact early_two_mark_maximal L₂ M.seed M.threshold two R room hp h1
  · change (∫ x,running (B L₃ (marks x)) R ∂P)≤_
    simp_rw [fun x => mono x R]
    rw [transfer (fun x => B L₃ x R)]
    exact ((deadline_mark_rows L₃ M.seed M.threshold 3 R three room hp h1 one_pos).1 R le_rfl).1

end GTAll.Service
