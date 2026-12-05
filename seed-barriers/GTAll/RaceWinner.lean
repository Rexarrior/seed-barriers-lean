import GTAll.RaceTransition

namespace GTAll.Clocks

open MeasureTheory ProbabilityTheory Set

noncomputable def firstWinner {m : ℕ} (r : Fin (m+2)) (w : Fin (m+2) → ℝ) : Fin (m+1) :=
  Tuple.sort (fun i => w (r.succAbove i)) 0

theorem winner_is_min {m : ℕ} (r : Fin (m+2)) (w : Fin (m+2) → ℝ) (j : Fin (m+1)) :
    w (r.succAbove (firstWinner r w))≤w (r.succAbove j) := by
  let T := fun i => w (r.succAbove i)
  let q := Tuple.sort T
  have le : (0:Fin (m+1))≤q.symm j := Fin.zero_le _
  simpa [T,q,firstWinner,Function.comp_apply] using Tuple.monotone_sort T le

theorem winner_eq_cell {m : ℕ} (r : Fin (m+2)) (j : Fin (m+1)) {w : Fin (m+2) → ℝ}
    (inj : Function.Injective w) : firstWinner r w=j ↔ w∈winnerCell r j := by
  constructor
  · rintro rfl i
    have lo := winner_is_min r w ((firstWinner r w).succAbove i)
    exact lt_of_le_of_ne lo (fun eq => ((firstWinner r w).succAbove_ne i) ((Fin.succAbove_right_injective (p:=r)) (inj eq)).symm)
  · intro win
    by_contra ne
    obtain ⟨i,eq⟩ := Fin.exists_succAbove_eq_iff.mpr ne
    have small := win i
    rw [eq] at small
    exact (not_lt_of_ge (winner_is_min r w j)) small

theorem winner_measurable {m : ℕ} (r : Fin (m+2)) : Measurable (firstWinner r) := by
  let U := fun (w : Fin (m+2) → ℝ) i => w (r.succAbove i)
  have mu : Measurable U := measurable_pi_lambda _ fun i => measurable_pi_apply (r.succAbove i)
  apply measurable_to_countable'
  intro j
  have eq : (firstWinner r) ⁻¹' {j}=⋃ p : Equiv.Perm (Fin (m+1)),if p 0=j then U ⁻¹' rankCell p else ∅ := by
    ext w
    constructor
    · intro h; exact mem_iUnion.mpr ⟨Tuple.sort (U w),by
        have val : Tuple.sort (U w) 0=j := h
        simp [val,rankCell]⟩
    · intro h
      obtain ⟨p,hp⟩ := mem_iUnion.mp h
      split_ifs at hp with yes
      · have id : Tuple.sort (U w)=p := hp
        change Tuple.sort (U w) 0=j; rw [id,yes]
      · exact hp.elim
  rw [eq]; apply MeasurableSet.iUnion
  intro p; split_ifs
  · exact (rank_cell_measurable _).preimage mu
  · exact MeasurableSet.empty

noncomputable def winnerOutput {m : ℕ} (r : Fin (m+2)) (w : Fin (m+2) → ℝ) :=
  let j := firstWinner r w
  (j,(firstGap r j w,remainingGaps r j w))

theorem winner_output_measurable {m : ℕ} (r : Fin (m+2)) : Measurable (winnerOutput r) := by
  let f := fun (w : Fin (m+2) → ℝ) (j : Fin (m+1)) => (firstGap r j w,remainingGaps r j w)
  have h : Measurable (fun p : (Fin (m+2) → ℝ) × Fin (m+1) => f p.1 p.2) :=
    measurable_from_prod_countable (fun j => measurable_transition r j)
  exact (winner_measurable r).prodMk (h.comp (measurable_id.prodMk (winner_measurable r)))

end GTAll.Clocks
