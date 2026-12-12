import Hypercube.RankTime

/-! A label response supported at one seed can be nonzero only along a causal
path from that seed. The propagation argument also allows prescribed parents. -/
namespace Hypercube.RankTime

open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube

variable {d r : ℕ} {A : Set (Vertex d)}

/-- Follow a nonzero response backward along any prescribed relation that
always offers an earlier nonzero neighbour of a nonseed. -/
theorem cone_walk (hA : Percolates (hypercube d) r A) {a x : Vertex d}
    {nonzero : Vertex d → Prop} {parent : Vertex d → Vertex d → Prop}
    (hSeed : ∀ y ∈ A, nonzero y → y = a)
    (hStep : ∀ y ∉ A, nonzero y → ∃ z, nonzero z ∧ parent z y ∧
      (hypercube d).Adj z y ∧ firstRound hA z < firstRound hA y)
    (hx : nonzero x) :
    ∃ w : (hypercube d).Walk a x,
      w.support.IsChain (fun u v => parent u v ∧ firstRound hA u < firstRound hA v) ∧
      w.length ≤ firstRound hA x := by
  generalize he : firstRound hA x = n
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases hxa : x ∈ A
    · obtain rfl := hSeed x hxa hx
      exact ⟨.nil, List.isChain_singleton _, by simp⟩
    · obtain ⟨y, hy, hpar, hadj, htime⟩ := hStep x hxa hx
      obtain ⟨w, hw, hlen⟩ := ih (firstRound hA y) (he ▸ htime) hy rfl
      refine ⟨w.concat hadj, ?_, ?_⟩
      · rw [SimpleGraph.Walk.support_concat]
        apply hw.append (List.isChain_singleton x)
        intro u hu v hv
        have hu' : y = u := by simpa [List.getLast?_eq_some_getLast w.support_ne_nil] using hu
        have hv' : x = v := by simpa using hv
        exact hu' ▸ hv' ▸ ⟨hpar, htime⟩
      · rw [SimpleGraph.Walk.length_concat]
        omega

/-- Causal propagation along the prescribed parents advances at most one unit
of Hamming distance in each round. -/
theorem cone_distance_of_parents (hA : Percolates (hypercube d) r A) {a x : Vertex d}
    {nonzero : Vertex d → Prop} {parent : Vertex d → Vertex d → Prop}
    (hSeed : ∀ y ∈ A, nonzero y → y = a)
    (hStep : ∀ y ∉ A, nonzero y → ∃ z, nonzero z ∧ parent z y ∧
      (hypercube d).Adj z y ∧ firstRound hA z < firstRound hA y)
    (hx : nonzero x) : Time.dist a x ≤ firstRound hA x := by
  obtain ⟨w, _, hlen⟩ := cone_walk hA hSeed hStep hx
  exact (hammingDist_le_length w).trans hlen

/-- Zero propagation from any threshold-sized family of zero neighbours
restricts the response of one seed to its synchronous cone. -/
theorem cone_distance_le_firstRound (hA : Percolates (hypercube d) r A) {a x : Vertex d}
    {nonzero : Vertex d → Prop}
    (hSeed : ∀ y ∈ A, nonzero y → y = a)
    (hZero : ∀ y (S : Set (Vertex d)),
      (∀ z ∈ S, ¬ nonzero z) → r ≤ ((hypercube d).neighborSet y ∩ S).ncard → ¬ nonzero y)
    (hx : nonzero x) : Time.dist a x ≤ firstRound hA x := by
  classical
  have hStep (y : Vertex d) (hyA : y ∉ A) (hy : nonzero y) :
      ∃ z, nonzero z ∧ True ∧ (hypercube d).Adj z y ∧ firstRound hA z < firstRound hA y := by
    have hmem := firstRound_mem hA y
    cases he : firstRound hA y with
    | zero =>
      rw [he] at hmem
      exact (hyA hmem).elim
    | succ n =>
      rw [he] at hmem
      have hCount : r ≤ ((hypercube d).neighborSet y ∩ infectIter (hypercube d) r A n).ncard := by
        rcases hmem with hOld | hNew
        · have := firstRound_le hA hOld
          omega
        · exact hNew
      obtain ⟨z, hz, hzn⟩ : ∃ z ∈ (hypercube d).neighborSet y ∩
          infectIter (hypercube d) r A n, nonzero z := by
        by_contra! h
        exact hZero y _ h (by simpa [← Set.inter_assoc] using hCount) hy
      exact ⟨z, hzn, trivial, hz.1.symm, Nat.lt_succ_of_le (firstRound_le hA hz.2)⟩
  exact cone_distance_of_parents hA hSeed hStep hx

/-- At the antipode, a label triggered by a single seed cannot appear before
round `d`. -/
theorem cone_antipode_le_completion {a : Vertex d} {n : ℕ}
    (hA : Percolates (hypercube d) r A) (hFull : infectIter (hypercube d) r A n = Set.univ)
    {nonzero : Vertex d → Prop}
    (hSeed : ∀ y ∈ A, nonzero y → y = a)
    (hZero : ∀ y (S : Set (Vertex d)),
      (∀ z ∈ S, ¬ nonzero z) → r ≤ ((hypercube d).neighborSet y ∩ S).ncard → ¬ nonzero y)
    (hx : nonzero (fun i => !(a i))) : d ≤ n := by
  have h := cone_distance_le_firstRound hA hSeed hZero hx
  have hDist : Time.dist a (fun i => !(a i)) = d := by
    unfold Time.dist
    rw [Finset.filter_true_of_mem]
    · simp
    · intro i _
      change a i ≠ !(a i)
      cases a i <;> decide
  rw [hDist] at h
  exact h.trans (firstRound_le hA (by simp [hFull]))

/-- A polynomial label that vanishes on all seeds except `a` and is nonzero
at the antipode of `a` certifies at least `d` rounds to completion. -/
theorem localized_field_antipode_le_completion {a o : Vertex d} {n : ℕ}
    (hA : Percolates (hypercube d) r A) (hFull : infectIter (hypercube d) r A n = Set.univ)
    {c : Params d r}
    (hSeed : ∀ y ∈ A, y ≠ a → fieldP c (support o y) = 0)
    (hx : fieldP c (support o (fun i => !(a i))) ≠ 0) : d ≤ n := by
  apply cone_antipode_le_completion hA hFull (nonzero := fun y => fieldP c (support o y) ≠ 0)
  · intro y hy hnz
    by_contra hne
    exact hnz (hSeed y hy hne)
  · intro y S hZero hCount hnz
    exact hnz (propagate o c (fun z hz => not_ne_iff.mp (hZero z hz)) hCount)
  · exact hx

end Hypercube.RankTime
