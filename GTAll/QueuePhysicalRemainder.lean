import GTAll.QueueWordResidual
import GTAll.QueueActualProfileCap

namespace GTAll.Service
open Finset GTAll.Quenched GTAll.Path GTAll.Revealment
open Classical
variable {V C : Type*} [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C]

/-- Total rank using the physical word's component columns at the last early
service rank. -/
noncomputable def terminalWordRank (M : Model V C) (order : List (C × V)) (f : ℕ)
    (w : PhysicalCell V f (Fintype.card V) → Bool) : ℕ :=
  f+ordinaryMass (fun c => (members M c).card) (initial order (∅ : Finset C)).seen f (wordColumns M w) f

/-- The conditional mean-profile error of an individual seed sample, maximized
over all integer early services. -/
noncomputable def queueProfileMaximum (M : Model V C) (order : List (C × V)) (f : ℕ)
    (p : ℝ) (ρ : ℕ → ℝ) : ℝ :=
  running (fun h => (h:ℝ)+expectedMass M (initial order (∅ : Finset C)).seen p h-ρ h) f

/-- The absolute running error inside eq:qc-sup. Both the queue and its
ordinary mass use the two arrays of the very same word. -/
noncomputable def physicalQueueRemainder (M : Model V C) (order : List (C × V)) (f : ℕ)
    (p k₀ : ℝ) (ρ : ℕ → ℝ) (w : PhysicalCell V f (Fintype.card V) → Bool) : ℝ :=
  let n := Fintype.card V
  let z (c : C) := (members M c).card
  let seeded := (initial order (∅ : Finset C)).seen
  let T := ((M.slow.filter (fun v => M.threshold v=2)).card:ℝ)
  let X := ordinaryMass z seeded f (wordColumns M w)
  let Z (h : ℕ) := (X h:ℝ)-expectedMass M seeded p h
  let Q := hybridQueue M.slow M.seed M.threshold z seeded n f (wordColumns M w) (wordMarks w)
  running (fun h => (Q h:ℝ)-(k₀+T*p^2*(ρ h)^2/2-h)-T*p^2*(ρ h)*Z h) f

end GTAll.Service
