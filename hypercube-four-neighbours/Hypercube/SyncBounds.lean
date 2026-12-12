import Hypercube.SyncTime

namespace Hypercube.Time
open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {r : ℕ} {A : Set V}

/-- Once two consecutive rounds agree, percolation forces that round to be full. -/
theorem full_of_stationary (hp : Percolates G r A) {n : ℕ}
    (h : infectIter G r A (n+1) = infectIter G r A n) :
    infectIter G r A n = Set.univ := by
  have stable (k : ℕ) : infectIter G r A (n+k) = infectIter G r A n := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change infectStep G r (infectIter G r A (n+k)) = _
      rw [ih]; exact h
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨k,hk⟩ := hp x
  rw [← stable k]
  exact iter_mono_time k _ (by omega) hk

theorem full_by_card (hp : Percolates G r A) :
    infectIter G r A (Fintype.card V) = Set.univ := by
  have growth (n : ℕ) (hn : infectIter G r A n ≠ Set.univ) :
      n ≤ (infectIter G r A n).ncard := by
    induction n with
    | zero => omega
    | succ n ih =>
      have sub := iter_mono_time (G := G) (r := r) (A := A) n (n+1) (by omega)
      have prev : infectIter G r A n ≠ Set.univ := by
        intro e
        apply hn
        exact Set.eq_univ_of_univ_subset (e ▸ sub)
      have lt : infectIter G r A n ⊂ infectIter G r A (n+1) :=
        Set.ssubset_iff_subset_ne.mpr ⟨sub, fun e => prev (full_of_stationary hp e.symm)⟩
      have := Set.ncard_lt_ncard lt
      exact (ih prev).trans_lt this
  by_contra hn
  have := growth _ hn
  have := Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr hn)
  simp only [Set.ncard_univ, Nat.card_eq_fintype_card] at this
  omega

theorem cube_full_by_card {d r : ℕ} {A : Set (Vertex d)}
    (hp : Percolates (hypercube d) r A) :
    infectIter (hypercube d) r A (2^d) = Set.univ := by
  simpa [Vertex] using full_by_card hp

/-- Each differing coordinate supplies a distinct neighbour one layer closer to the centre. -/
theorem grow_ball {d k n : ℕ} {o : Vertex d} {A : Set (Vertex d)} (hk : 3 ≤ k)
    (h : ∀ x, dist x o ≤ k → x ∈ infectIter (hypercube d) 4 A n) :
    ∀ x, dist x o ≤ k+1 → x ∈ infectIter (hypercube d) 4 A (n+1) := by
  classical
  intro x hx
  by_cases near : dist x o ≤ k
  · exact Or.inl (h x near)
  let S := Finset.univ.filter (fun i => x i ≠ o i)
  have size : S.card = k+1 := by change dist x o = k+1; omega
  let f (i : Fin d) : Vertex d := Function.update x i (o i)
  have fi {i j : Fin d} (hi : i ∈ S) (eq : f i = f j) : i = j := by
    by_contra hij
    have := congrFun eq i
    simp [f, Function.update_of_ne hij] at this
    exact (Finset.mem_filter.mp hi).2 this.symm
  apply Or.inr
  calc
    4 ≤ (S.image f).card := by rw [Finset.card_image_of_injOn (fun i hi j _ => fi hi), size]; omega
    _ ≤ _ := by
      rw [← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard ?_ (Set.toFinite _)
      intro y hy
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
      have diff := (Finset.mem_filter.mp hi).2
      have edge : DiffOne x (f i) := by
        refine ⟨i, ?_, ?_⟩
        · simpa [f] using diff
        · intro j hj; simp [f, Function.update_of_ne hj]
      refine ⟨⟨fun eq => edge.choose_spec.1 (congrFun eq _), Or.inl edge⟩, h _ ?_⟩
      have hf : (Finset.univ.filter (fun j => f i j ≠ o j)) = S.erase i := by
        ext j
        by_cases e : j = i
        · subst j; simp [f]
        · simp [f,S,Function.update_of_ne e,e]
      rw [dist, hf, Finset.card_erase_of_mem hi, size]
      omega

theorem full_after_ball_three {d K : ℕ} {A : Set (Vertex d)} {o : Vertex d}
    (h : ∀ x, dist x o ≤ 3 → x ∈ infectIter (hypercube d) 4 A K) :
    infectIter (hypercube d) 4 A (K+(d-3)) = Set.univ := by
  have layers (i : ℕ) : ∀ x, dist x o ≤ 3+i → x ∈ infectIter (hypercube d) 4 A (K+i) := by
    induction i with
    | zero => exact h
    | succ i ih => exact grow_ball (Nat.le_add_right 3 i) ih
  apply Set.eq_univ_of_forall
  intro x
  apply layers
  have hh : dist x o ≤ d := by
    unfold dist
    exact (Finset.card_filter_le _ _).trans_eq (by simp)
  omega

end Hypercube.Time
