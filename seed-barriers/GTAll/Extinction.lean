import GTAll.Closure

namespace GTAll
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (R : V → ℕ)

/-- A set with too few external neighbours at every vertex remains inactive
    whenever it contains no seeds. -/
theorem protected_set (S U : Finset V) (seed : Disjoint S U)
    (externalDegree : ∀ v ∈ U, (G.neighborFinset v \ U).card < R v) :
    Disjoint (closure G R S) U := by
  have grow : step G R Uᶜ ⊆ Uᶜ := by
    intro v hv
    rcases mem_union.mp hv with old | hit
    · exact old
    apply mem_compl.mpr
    intro hU
    have h := (mem_filter.mp hit).2
    exact (not_le_of_gt (externalDegree v hU)) (by simpa [sdiff_eq] using h)
  exact Finset.disjoint_left.mpr (fun v hv hU => mem_compl.mp
    ((closure_least G R S).2.2 Uᶜ (fun _ h => mem_compl.mpr (Finset.disjoint_left.mp seed h))
      (Subset.antisymm grow (subset_step G R _)) hv) hU)

/-- Both ends of an unseeded adjacent pair at full-degree threshold stay
    inactive, without any assumption on the other thresholds. -/
theorem protected_pair (S : Finset V) (u v : V) (edge : G.Adj u v)
    (hu : u ∉ S) (hv : v ∉ S) (ru : G.degree u ≤ R u) (rv : G.degree v ≤ R v) :
    u ∉ closure G R S ∧ v ∉ closure G R S := by
  let U : Finset V := {u,v}
  have out (i j : V) (adj : G.Adj i j) (hj : j ∈ U) :
      (G.neighborFinset i \ U).card < G.degree i := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨sdiff_subset, fun he => ?_⟩
    have hin : j ∈ G.neighborFinset i := (G.mem_neighborFinset i j).mpr adj
    have hy : j ∈ G.neighborFinset i \ U := he.symm ▸ hin
    exact (mem_sdiff.mp hy).2 hj
  have huU : u ∈ U := by simp [U]
  have hvU : v ∈ U := by simp [U]
  have d := protected_set G R S U (by simp [U, Finset.disjoint_left, hu, hv];
                                       aesop) (by
    intro i hi
    simp only [U, mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact (out _ _ edge hvU).trans_le ru
    · exact (out _ _ edge.symm huU).trans_le rv)
  exact ⟨fun h => Finset.disjoint_left.mp d h huU, fun h => Finset.disjoint_left.mp d h hvU⟩

/-- Active set after sending marks from the vertices U, including the seeds. -/
def markedActive (S U : Finset V) : Finset V :=
  S ∪ univ.filter (fun v => R v ≤ (G.neighborFinset v ∩ U).card)

/-- Used vertices must be active, and vertices can be used only once.
    Extinction is derived from the first saturation of the graph exploration. -/
theorem service_extinction (S : Finset V) (used : ℕ → Finset V) (T : ℕ)
    (initial : used 0 = ∅)
    (advance : ∀ t < T, ∃ v ∈ markedActive G R S (used t), v ∉ used t ∧
      used (t+1) = insert v (used t))
    (stop : markedActive G R S (used T) ⊆ used T) :
    used T = closure G R S ∧ (used T).card = T ∧
    (∀ t < T, t < (markedActive G R S (used t)).card) ∧
    (markedActive G R S (used T)).card = T := by
  have bounds (t : ℕ) (ht : t ≤ T) :
      (used t ⊆ closure G R S) ∧ used t ⊆ markedActive G R S (used t) ∧ (used t).card = t := by
    induction t with
    | zero => simp [initial]
    | succ t ih =>
      obtain ⟨hc,ha,hcard⟩ := ih (by omega)
      obtain ⟨v,hv,hn,hh⟩ := advance t (by omega)
      have mono : markedActive G R S (used t) ⊆ markedActive G R S (insert v (used t)) := by
        apply union_subset_union_right
        intro w h
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2.trans (card_le_card
          (inter_subset_inter (Subset.rfl) (subset_insert _ _)))⟩
      have hvC : v ∈ closure G R S := by
        rcases mem_union.mp hv with seed | hit
        · exact (closure_least G R S).1 seed
        · rw [← closure_fixed G R S]
          exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hit).2.trans
            (card_le_card (inter_subset_inter (Subset.rfl) hc))⟩)
      rw [hh]
      exact ⟨insert_subset hvC hc, insert_subset (mono hv) (ha.trans mono),
        by rw [card_insert_of_not_mem hn,hcard]⟩
  obtain ⟨inc, act, size⟩ := bounds T le_rfl
  have seed : S ⊆ used T := subset_union_left.trans stop
  have fixed : step G R (used T) = used T := by
    apply Subset.antisymm _ (subset_step G R _)
    intro v hv
    rcases mem_union.mp hv with old | new
    · exact old
    · exact stop (mem_union_right _ new)
  refine ⟨Subset.antisymm inc ((closure_least G R S).2.2 _ seed fixed), size, ?_,
    (congrArg card (Subset.antisymm stop act)).trans size⟩
  intro t ht
  obtain ⟨_, ha, hh⟩ := bounds t ht.le
  obtain ⟨v,hv,hn,_⟩ := advance t ht
  apply lt_of_eq_of_lt hh.symm
  exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨ha, fun he => hn (he.symm ▸ hv)⟩)

end GTAll
