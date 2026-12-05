import GTAll.QuenchedPassingEnvironmentGood
import GTAll.QueueProfilePresentation

namespace GTAll.Service
open Finset GTAll.Quenched GTAll.Path

/-- Keep the enumerator explicit when the graph is later replaced by an
observed induced graph. The seed, component walk and deadline coefficients
are identical in the two presentations. -/
def displayedMask {n : ℕ} (r : Fin n → ℕ) (H : SimpleGraph (Ordinary r))
    (enum : Fintype H.ConnectedComponent) (eqc : DecidableEq H.ConnectedComponent)
    (S : Finset (Fin n)) (ord scan : Equiv.Perm (Fin n))
    (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n))
    (c d q B D a C m θ : ℝ) : Prop :=
  letI := enum
  letI := eqc
  manuscriptDeadlineMask (graphModel r H S (fun _ => 0) (labelOrder scan) (graphWalk r H walk) n (n+1) none)
    (graphInitial r H S (labelOrder ord)) c d q B D a C m θ

theorem observed_mask_presentation {n : ℕ} (r : Fin n → ℕ) (H : SimpleGraph (Ordinary r))
    (i j : Fintype H.ConnectedComponent) (a b : DecidableEq H.ConnectedComponent)
    (S : Finset (Fin n)) (ord scan : Equiv.Perm (Fin n))
    (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n)) (c d q B D h C m θ : ℝ) :
    displayedMask r H i a S ord scan walk c d q B D h C m θ ↔
    displayedMask r H j b S ord scan walk c d q B D h C m θ := by
  cases Subsingleton.elim i j
  cases Subsingleton.elim a b
  rfl

theorem observed_running_presentation {n : ℕ} (r : Fin n → ℕ) (H : SimpleGraph (Ordinary r))
    (i j : Fintype H.ConnectedComponent) (a b : DecidableEq H.ConnectedComponent)
    (S : Finset (Fin n)) (p γ : ℝ) (f : ℕ) :
    running (@profileError _ _ i (@ordinaryBlock _ _ r H a) p γ S) f =
    running (@profileError _ _ j (@ordinaryBlock _ _ r H b) p γ S) f := by
  cases Subsingleton.elim i j
  cases Subsingleton.elim a b
  rfl

end GTAll.Service
