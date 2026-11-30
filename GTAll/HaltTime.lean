import GTAll.StoppedExploration

namespace GTAll.ClockQueue

open Finset MeasureTheory Set GTAll.Clocks

def finish {E : Type*} (time : E → ℝ) (start : ℝ) (pairs : List (E × E)) :=
  pairs.foldl (fun _ e => time e.2) start

theorem finish_measurable {n : ℕ} (pairs : List (Fin n × Fin n)) (u : (Fin n → ℝ) → ℝ) (hu : Measurable u) :
    Measurable (fun time => finish time (u time) pairs) := by
  induction pairs generalizing u with
  | nil => exact hu
  | cons e p ih => exact ih (fun w => w e.2) (measurable_pi_apply _)

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def haltTime {n : ℕ} [Nonempty (Fin n)] (owner : Fin n → V) (R : V → ℕ) (seed : Finset V)
    (k : ℕ) (time : Fin n → ℝ) :=
  finish time 0 (activePrefix owner R seed k ∅ (priorityList (Tuple.sort time)))

theorem halt_measurable {n : ℕ} [Nonempty (Fin n)] (owner : Fin n → V) (R : V → ℕ) (seed : Finset V) (k : ℕ) :
    Measurable (haltTime owner R seed k) := by
  intro s hs
  let T (p : Equiv.Perm (Fin n)) := fun w : Fin n → ℝ => finish w 0 (activePrefix owner R seed k ∅ (priorityList p))
  have m (p : Equiv.Perm (Fin n)) : Measurable (T p) := finish_measurable _ _ measurable_const
  have eq : haltTime owner R seed k ⁻¹' s=⋃ p,rankCell p ∩ (T p ⁻¹' s) := by
    ext w
    simp only [mem_iUnion,mem_inter_iff,rankCell,mem_setOf_eq,Set.mem_preimage]
    constructor
    · intro h; exact ⟨Tuple.sort w,rfl,h⟩
    · rintro ⟨p,e,h⟩; subst p; exact h
  rw [eq]; exact MeasurableSet.iUnion (fun p => (rank_cell_measurable p).inter (m p hs))

theorem journey_finish {E : Type*} [DecidableEq E] {owner : E → V} {R : V → ℕ} {seed : Finset V}
    {time : E → ℝ} {u s b τ t c p} (path : Journey owner R seed time u s b τ t c p) :
    finish time u p=τ := by
  induction path with
  | stop _ => rfl
  | ring _ _ _ _ _ ih => exact ih

end GTAll.ClockQueue
