import Hypercube.RankTime
import Hypercube.TimeWitness
import Hypercube.TenTime

namespace Hypercube.Time
open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube

/-- A common deadline for the innermost four layers of an optimal localized witness. -/
def BallDeadline (d K : ℕ) (o : Vertex d) : Prop :=
  ∃ A : Set (Vertex d), A.ncard = m (hypercube d) 4 ∧
    (∀ x ∈ A, dist x o ≤ 8) ∧ (∀ x, dist x o ≤ 3 → x ∈ infectIter (hypercube d) 4 A K)

theorem sandwich_of_deadline {d K : ℕ} (hd : 6 ≤ d) {o : Vertex d}
    (h : BallDeadline d K o) :
    ((d-3 : ℕ) : WithTop ℕ) ≤ t d ∧ t d ≤ tR d 8 o ∧
      tR d 8 o ≤ ((K+(d-3) : ℕ) : WithTop ℕ) := by
  obtain ⟨A,hc,hr,hb⟩ := h
  exact ⟨RankTime.t_lower hd,t_le_tR _ _ _,(tR_le hc hr).trans (time_le (full_after_ball_three hb))⟩

theorem deadline_of_le_ten {d : ℕ} (h : d ≤ 10) (o : Vertex d) :
    BallDeadline d (2^10) o := by
  have bound : tR d 8 o ≤ ((2^10 : ℕ) : WithTop ℕ) := by
    rw [tR_eight_eq_t_of_le_ten h]
    exact (t_le_cube_card d).trans (WithTop.coe_le_coe.mpr (Nat.pow_le_pow_right (by decide) h))
  obtain ⟨A,hc,hr,hf⟩ := tR_le_iff.mp bound
  exact ⟨A,hc,hr,fun x _ => hf ▸ Set.mem_univ x⟩

end Hypercube.Time
