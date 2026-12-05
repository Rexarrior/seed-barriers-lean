import GTAll.MarkPolicy

namespace GTAll.Marks
open Finset MeasureTheory
variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}

/-- Original Bernoulli variables for distinct unordered pairs. Diagonal
    coordinates and dummy coordinates do not affect this simple graph. -/
def graph (ω : Address n V → Bool) : SimpleGraph V where
  Adj i j := i ≠ j ∧ ω (Sum.inl s(i,j)) = true
  symm i j h := ⟨Ne.symm h.1, by rw [Sym2.eq_swap]; exact h.2⟩
  loopless i h := h.1 rfl

instance (ω : Address n V → Bool) : DecidableRel (graph ω).Adj :=
  fun i j => inferInstanceAs (Decidable (i ≠ j ∧ ω (.inl s(i,j)) = true))

theorem original_edges (μ : Measure Bool) [IsProbabilityMeasure μ] :
    (Measure.pi (fun _ : Address n V => μ)).map
      (fun ω (e : {e : Sym2 V // ¬e.IsDiag}) => ω (.inl e.val)) =
       Measure.pi (fun _ : {e : Sym2 V // ¬e.IsDiag} => μ) := by
  classical
  let addr (_ : {e : Sym2 V // ¬e.IsDiag} → Bool) (i : {e : Sym2 V // ¬e.IsDiag}) :
      Address n V := Sum.inl i.val
  have h := replay_product μ (fun _ => 0) addr (fun _ _ _ _ => rfl)
    (fun _ _ _ he => Subtype.ext (Sum.inl.inj he)) 1 (fun _ => Nat.zero_lt_one)
  simpa [replay, addr] using h

omit [Fintype V] [DecidableEq V] in
theorem count_step (x : Cell n V → Bool) (i : Fin n) (v : V) :
    count x (i.val+1) v = count x i.val v + if x (i,v) then 1 else 0 := by
  unfold count
  let C := univ.filter (fun j : Fin n => j.val < i.val ∧ x (j,v) = true)
  have hnot : i ∉ C := by simp [C]
  cases hbit : x (i,v) with
  | false =>
    have hh : (univ.filter (fun j : Fin n => j.val < i.val+1 ∧ x (j,v) = true)) = C := by
      ext j
      by_cases h : j = i
      · simp [h,C,hbit]
      · have ne : j.val ≠ i.val := fun he => h (Fin.ext he)
        simp [C, show j.val < i.val+1 ↔ j.val < i.val by omega]
    rw [hh]; simp [C]
  | true =>
    have hh : (univ.filter (fun j : Fin n => j.val < i.val+1 ∧ x (j,v) = true)) = insert i C := by
      ext j
      by_cases h : j = i
      · simp [h,hbit]
      · have ne : j.val ≠ i.val := fun he => h (Fin.ext he)
        simp [C,h,show j.val < i.val+1 ↔ j.val < i.val by omega]
    rw [hh, card_insert_of_not_mem hnot]; simp [C]

set_option maxHeartbeats 500000 in
theorem graph_extinction_labels (hn : Fintype.card V ≤ n) (S : Finset V) (R : V → ℕ)
    (ω : Address n V → Bool) :
    let x := latent S R ω
    let T := (closure (graph ω) R S).card
    T ≤ n ∧ (active S R x T).card = T ∧ (∀ t < T, t < (active S R x t).card) ∧
      active S R x T = closure (graph ω) R S := by
  classical
  let x := latent S R ω
  let G := graph ω
  let U := used S R x
  let A := active S R x
  let send := source S R x
  have bits (c : Cell n V) : ω (addr S R x c) = x c :=
    (replay_fiber _ _ (addr_causal S R) ω n (fun j => j.1.isLt) x).mp rfl c
  have grows (t : ℕ) (v : V) (hv : send t = some v) : U (t+1) = insert v (U t) := by
    change insertChoice (U t) (send t) = _
    rw [hv]; rfl
  have fresh {t : ℕ} {v : V} (hv : send t = some v) : v ∈ A t ∧ v ∉ U t :=
    mem_sdiff.mp (pick_mem hv)
  have size (k : ℕ) (live : ∀ t < k, send t ≠ none) : (U k).card = k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      obtain ⟨v,hv⟩ := Option.ne_none_iff_exists'.mp (live k (by omega))
      rw [grows _ _ hv, card_insert_of_not_mem (fresh hv).2, ih (fun t ht => live t (by omega))]
  have stopExists : ∃ k, k ≤ n ∧ send k = none := by
    by_contra! h
    have hh := size (n+1) (fun t ht => h t (by omega))
    have hmax := card_le_univ (U (n+1))
    omega
  let T := Nat.find stopExists
  have hT := Nat.find_spec stopExists
  have ltT (k : ℕ) (hk : k < T) : send k ≠ none := fun h =>
    (Nat.find_min stopExists hk) ⟨by omega,h⟩
  have inv (k : ℕ) (hk : k ≤ T) :
      (∀ w ∉ U k, count x k w = (G.neighborFinset w ∩ U k).card) ∧
      U k ⊆ A k ∧ U k ⊆ markedActive G R S (U k) := by
    induction k with
    | zero => simp [U, used, count]
    | succ k ih =>
      obtain ⟨old, ra, ga⟩ := ih (by omega)
      obtain ⟨v,hv⟩ := Option.ne_none_iff_exists'.mp (ltT k (by omega))
      let i : Fin n := ⟨k,by omega⟩
      have hh := grows _ _ hv
      have src := fresh hv
      have ca (w : V) : count x (k+1) w = count x k w + if x (i,w) then 1 else 0 :=
        count_step x i w
      have monoA : A k ⊆ A (k+1) := by
        intro w hw
        rcases mem_union.mp hw with seed | hit
        · exact mem_union_left _ seed
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hit).2.trans
            (by rw [ca]; omega)⟩)
      have monoG : markedActive G R S (U k) ⊆ markedActive G R S (U (k+1)) := by
        apply union_subset_union_right
        intro w hw
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2.trans (card_le_card
          (inter_subset_inter (Subset.rfl) (used_mono S R x (Nat.le_succ k))))⟩
      have vg : v ∈ markedActive G R S (U k) := by
        rcases mem_union.mp src.1 with seed | hit
        · exact mem_union_left _ seed
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, old v src.2 ▸ (mem_filter.mp hit).2⟩)
      refine ⟨?_, hh ▸ insert_subset (monoA src.1) (ra.trans monoA), ?_⟩
      · intro w hnew
        rw [hh, mem_insert] at hnew
        have hw := not_or.mp hnew
        have bit := bits (i,w)
        have ad : addr S R x (i,w) = Sum.inl s(v,w) := by
          simp only [addr, show source S R x i.val = some v from hv]
          exact if_pos ⟨hw.2,Ne.symm hw.1⟩
        rw [ad] at bit
        have edge : v ∈ G.neighborFinset w ↔ x (i,w) = true := by
          rw [G.mem_neighborFinset]
          change w ≠ v ∧ ω (.inl s(w,v)) = true ↔ _
          rw [Sym2.eq_swap (a := w) (b := v), bit]
          simp [hw.1]
        rw [hh, ca, old w hw.2]
        by_cases hadj : v ∈ G.neighborFinset w
        · rw [if_pos (edge.mp hadj)]
          have eqset : G.neighborFinset w ∩ insert v (U k) =
              insert v (G.neighborFinset w ∩ U k) := inter_insert_of_mem hadj
          rw [eqset,card_insert_of_not_mem (fun h => src.2 (mem_inter.mp h).2)]
        · have hfalse : x (i,w) = false := Bool.eq_false_iff.mpr (fun h => hadj (edge.mpr h))
          simp only [hfalse, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          rw [inter_insert_of_not_mem hadj]
      · have aux := insert_subset (monoG vg) (ga.trans monoG)
        simpa only [← hh] using aux
  have exactA (k : ℕ) (hk : k ≤ T) : A k = markedActive G R S (U k) := by
    obtain ⟨counts,ra,ga⟩ := inv k hk
    ext v
    by_cases h : v ∈ U k
    · exact iff_of_true (ra h) (ga h)
    · simp only [A,active,markedActive,mem_union,mem_filter,mem_univ,true_and,counts v h]
  have sev := service_extinction G R S U T rfl (by
    intro k hk
    obtain ⟨v,hv⟩ := Option.ne_none_iff_exists'.mp (ltT k hk)
    exact ⟨v,exactA k hk.le ▸ (fresh hv).1,(fresh hv).2,grows _ _ hv⟩) (by
      rw [← exactA T le_rfl]
      exact sdiff_eq_empty_iff_subset.mp ((pick_none _).mp hT.2))
  have ts : (closure G R S).card = T := sev.1 ▸ sev.2.1
  change (closure G R S).card ≤ n ∧ _ ∧ _
  rw [ts]
  refine ⟨hT.1, ?_, ?_, ?_⟩
  · change (A T).card = T
    rw [exactA T le_rfl]; exact sev.2.2.2
  · intro k hk
    change k < (A k).card
    rw [exactA k hk.le]; exact sev.2.2.1 k hk
  · change A T = closure G R S
    exact (Subset.antisymm (sdiff_eq_empty_iff_subset.mp ((pick_none _).mp hT.2))
      (inv T le_rfl).2.1).trans sev.1

theorem graph_extinction (hn : Fintype.card V ≤ n) (S : Finset V) (R : V → ℕ)
    (ω : Address n V → Bool) :
    let x := latent S R ω
    let T := (closure (graph ω) R S).card
    T ≤ n ∧ (active S R x T).card = T ∧ ∀ t < T, t < (active S R x t).card := by
  have h := graph_extinction_labels hn S R ω
  exact ⟨h.1,h.2.1,h.2.2.1⟩

end GTAll.Marks
