import Hypercube.SyncBounds

namespace Hypercube.Time
open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube
noncomputable section

/-- Finite time records the first full synchronous round. -/
theorem time_le_iff {d k : ℕ} {A : Set (Vertex d)} :
    time A ≤ (k : WithTop ℕ) ↔ infectIter (hypercube d) 4 A k = Set.univ := by
  refine ⟨?_,time_le⟩
  intro ht
  by_contra hn
  have hl : ((k+1 : ℕ) : WithTop ℕ) ≤ time A := by
    refine le_iInf fun n => le_iInf fun h => ?_
    change ((k+1 : ℕ) : WithTop ℕ) ≤ (n : WithTop ℕ)
    suffices hnk : k+1 ≤ n by exact_mod_cast hnk
    by_contra! hle
    apply hn
    apply Set.eq_univ_of_univ_subset
    exact h ▸ iter_mono_time (G := hypercube d) (r := 4) (A := A) n k (by omega)
  exact (fun hh => Nat.not_succ_le_self k (WithTop.coe_le_coe.mp hh)) (hl.trans ht)

theorem time_ne_top_iff {d : ℕ} {A : Set (Vertex d)} :
    time A ≠ ⊤ ↔ Percolates (hypercube d) 4 A := by
  refine ⟨fun h => ?_, fun h => ne_top_of_le_ne_top (WithTop.coe_ne_top) (time_le (cube_full_by_card h))⟩
  obtain ⟨n,hn⟩ := WithTop.ne_top_iff_exists.mp h
  have full := time_le_iff.mp hn.ge
  exact fun x => ⟨n,full ▸ Set.mem_univ x⟩

theorem tR_le_iff {d R k : ℕ} {o : Vertex d} :
    tR d R o ≤ (k : WithTop ℕ) ↔ ∃ A : Set (Vertex d),
    A.ncard = m (hypercube d) 4 ∧ (∀ x ∈ A, dist x o ≤ R) ∧
      infectIter (hypercube d) 4 A k = Set.univ := by
  refine ⟨?_,fun ⟨_,hc,hr,hf⟩ => (tR_le hc hr).trans (time_le hf)⟩
  intro h
  by_contra! hn
  have hl : ((k+1 : ℕ) : WithTop ℕ) ≤ tR d R o := by
    refine le_iInf fun A => le_iInf fun hc => le_iInf fun hr => ?_
    refine le_iInf fun n => le_iInf fun hf => ?_
    change ((k+1 : ℕ) : WithTop ℕ) ≤ (n : WithTop ℕ)
    suffices hnk : k+1 ≤ n by exact_mod_cast hnk
    by_contra! hle
    exact hn A hc hr (Set.eq_univ_of_univ_subset (hf ▸ iter_mono_time (G := hypercube d) (r := 4) (A := A) n k (by omega)))
  exact (fun hh => Nat.not_succ_le_self k (WithTop.coe_le_coe.mp hh)) (hl.trans h)

theorem t_le_cube_card (d : ℕ) : t d ≤ ((2^d : ℕ) : WithTop ℕ) := by
  have hn : {k : ℕ | ∃ A : Set (Vertex d), A.ncard = k ∧ Percolates (hypercube d) 4 A}.Nonempty :=
    ⟨_,Set.univ,rfl,fun x => ⟨0,Set.mem_univ x⟩⟩
  obtain ⟨A,hc,hp⟩ := Nat.sInf_mem hn
  exact (iInf₂_le A hc).trans (time_le (cube_full_by_card hp))

end
end Hypercube.Time
