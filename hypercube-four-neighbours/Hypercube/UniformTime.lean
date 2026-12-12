import Hypercube.LocalizationTime
import Hypercube.OddCanonical
import Hypercube.ExteriorBases
import Hypercube.SmallTime

namespace Hypercube.Time
open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube

private theorem odd_large {d : ℕ} (hd : 17 ≤ d) (ho : d % 2 = 1) (o : Vertex d) :
    tR d 8 o ≤ ((OddSections.deadline + (d-3) : ℕ) : WithTop ℕ) := by
  obtain ⟨c,A,hc,hr,hf⟩ := OddSections.bounded_odd d hd ho
  have h := time_le (full_after_ball_three hf)
  rw [← time_translateCenters o c A] at h
  refine (tR_le (o := o) ((translateCenters_ncard o c A).trans hc) ?_).trans h
  intro x hx
  rw [← dist_translateCenters o c x o,translateCenters_center]
  exact hr _ hx

private theorem assemble_bounds (K : ℕ)
    (even : ∀ d, d % 2 = 0 → ∀ o : Vertex d, tR d 8 o ≤ ((2^54 + (d-3) : ℕ) : WithTop ℕ))
    (odd : ∀ d, 17 ≤ d → d % 2 = 1 → ∀ o : Vertex d, tR d 8 o ≤ ((K + (d-3) : ℕ) : WithTop ℕ)) :
    ∀ d : ℕ, 6 ≤ d → ∀ o : Vertex d,
    ((d-3 : ℕ) : WithTop ℕ) ≤ t d ∧ t d ≤ tR d 8 o ∧ tR d 8 o ≤ ((d+(K+2^54+1024) : ℕ) : WithTop ℕ) := by
  let C := K + 2^54 + 1024
  intro d hd o
  refine ⟨RankTime.t_lower hd,t_le_tR _ _ _,?_⟩
  by_cases he : d % 2 = 0
  · apply (even d he o).trans
    exact_mod_cast (show 2^54+(d-3) ≤ d+C by dsimp [C]; omega)
  by_cases hl : 17 ≤ d
  · apply (odd d hl (by omega) o).trans
    exact_mod_cast (show K+(d-3) ≤ d+C by dsimp [C]; omega)
  have hc : (1024 : WithTop ℕ) ≤ ((d+C : ℕ) : WithTop ℕ) := by
    exact_mod_cast (show 1024 ≤ d+C by dsimp [C]; omega)
  apply le_trans _ hc
  by_cases ht : d ≤ 10
  · rw [tR_eight_eq_t_of_le_ten ht]
    apply (t_le_cube_card d).trans
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) ht)
  have hm : d = 11 ∨ d = 13 ∨ d = 15 := by omega
  rcases hm with rfl|rfl|rfl
  · exact (eleven_tR_le o (by decide)).trans (by decide)
  · exact (thirteen_tR_le o (by decide)).trans (by decide)
  · exact (fifteen_tR_le o (by decide)).trans (by decide)

def additiveConstant : ℕ := OddSections.deadline + 2^54 + 1024

theorem localization_time_explicit : ∀ d : ℕ, 6 ≤ d → ∀ o : Vertex d,
    ((d-3 : ℕ) : WithTop ℕ) ≤ t d ∧ t d ≤ tR d 8 o ∧
      tR d 8 o ≤ ((d+additiveConstant : ℕ) : WithTop ℕ) :=
  assemble_bounds OddSections.deadline EvenSections.even_localized_time (fun _ hd ho o => odd_large hd ho o)

/-- A single additive constant for all dimensions and all prescribed centres. -/
theorem localization_time :
    ∃ C : ℕ, ∀ d : ℕ, 6 ≤ d → ∀ o : Vertex d,
    ((d-3 : ℕ) : WithTop ℕ) ≤ t d ∧ t d ≤ tR d 8 o ∧ tR d 8 o ≤ ((d+C : ℕ) : WithTop ℕ) :=
  ⟨additiveConstant, localization_time_explicit⟩

end Hypercube.Time
