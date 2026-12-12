import Hypercube.SixTime

/-! Equality in the polynomial rank bound forces a percolating 18-set in `Q₆`
to be independent. -/
namespace Hypercube.Time

open Polynomial
open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube

-- Reuse the private rank lemmas without changing Rank's interface. These names
-- are available because Rank is a legacy Lean module.
local macro "rank_private% " id:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Hypercube.Rank (`Hypercube.Rank ++ id.getId)))

private theorem six_sample_surjective {A : Set (Vertex 6)}
    (hA : Percolates (hypercube 6) 4 A) (hCard : A.ncard = 18) :
    Function.Surjective ((rank_private% sample) A) := by
  classical
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank _).mp
    ((rank_private% sample_inj) hA)
  change Module.finrank ℚ (Rank.Params 6) = Module.finrank ℚ (A → Fin 4 → ℚ)
  rw [Module.finrank_pi_fintype, Module.finrank_pi_fintype]
  simp only [Module.finrank_pi, Fintype.card_fin, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Nat.cast_id, Set.fintypeCard_eq_ncard, hCard]
  rw [(rank_private% count)]
  decide

/-- A percolating set of size 18 in `Q₆` cannot contain adjacent seeds. -/
theorem six_percolating_eighteen_independent {A : Set (Vertex 6)}
    (hA : Percolates (hypercube 6) 4 A) (hCard : A.ncard = 18) :
    ∀ x ∈ A, ∀ y ∈ A, ¬ (hypercube 6).Adj x y := by
  classical
  intro x hx y hy hadj
  let a : A := ⟨x, hx⟩
  let b : A := ⟨y, hy⟩
  have hab : b ≠ a := fun e => hadj.ne (congrArg Subtype.val e.symm)
  let one : degreeLT ℚ 4 := ⟨1, mem_degreeLT.mpr (by simp)⟩
  let labels : A → Fin 4 → ℚ := fun v => if v = a then 0 else degreeLTEquiv ℚ 4 one
  obtain ⟨c, hc⟩ := six_sample_surjective hA hCard labels
  have ha : (rank_private% fieldP) c ((rank_private% support) x) = 0 := by
    have h := congrFun hc a
    change degreeLTEquiv ℚ 4 ⟨_, (rank_private% field_low) c ((rank_private% support) x)⟩ =
      labels a at h
    rw [show labels a = 0 by simp [labels], ← map_zero (degreeLTEquiv ℚ 4)] at h
    exact congrArg Subtype.val ((degreeLTEquiv ℚ 4).injective h)
  have hb : (rank_private% fieldP) c ((rank_private% support) y) = 1 := by
    have h := congrFun hc b
    change degreeLTEquiv ℚ 4 ⟨_, (rank_private% field_low) c ((rank_private% support) y)⟩ =
      labels b at h
    rw [show labels b = degreeLTEquiv ℚ 4 one by simp [labels, hab]] at h
    exact congrArg Subtype.val ((degreeLTEquiv ℚ 4).injective h)
  obtain ⟨i, _, hi⟩ := (rank_private% direction) hadj
  have hErase : ((rank_private% support) x).erase i = ((rank_private% support) y).erase i := by
    ext j
    by_cases hji : j = i
    · simp [hji]
    · rw [Finset.mem_erase, Finset.mem_erase]
      simp only [hji, true_and, not_false_eq_true, ne_eq]
      change (j ∈ Finset.univ.filter fun k => x k = true) ↔
        j ∈ Finset.univ.filter fun k => y k = true
      simp [hi j hji]
  have hEval : ((rank_private% fieldP) c ((rank_private% support) x)).eval (i.val : ℚ) =
      ((rank_private% fieldP) c ((rank_private% support) y)).eval (i.val : ℚ) := by
    rw [(rank_private% eval_erase) c _ i, hErase, ← (rank_private% eval_erase)]
  simp [ha, hb] at hEval

open SixCertificate (Word decode decode_surjective realization rounds flip)

/-- The finite statement remaining after the rank reduction. -/
def SixIndependentWordDeadlineExcluded : Prop :=
  ∀ B : Finset Word, B.card = 18 →
    (∀ x ∈ B, ∀ i : Fin 6, flip x i ∉ B) →
    rounds B 5 ≠ Finset.univ

/-- The finite exclusion is equivalent to the original five-round lower bound. -/
theorem six_deadline_iff_independent_word :
    SixDeadlineFiveExcluded ↔ SixIndependentWordDeadlineExcluded := by
  let o : Vertex 6 := fun _ => false
  have hDecode (x : Word) : decode o x = bits 6 x.val := by
    funext j
    simp [o, decode]
  constructor
  · intro h B hCard _ hFull
    apply h (realization o B) (by rwa [SixCertificate.card_realization])
    rw [SixCertificate.realization_rounds, hFull]
    exact Set.eq_univ_of_forall fun v => by
      obtain ⟨x, rfl⟩ := decode_surjective o v
      exact (SixCertificate.mem_realization o _ x).2 (Finset.mem_univ _)
  · classical
    intro h A hCard hFull
    let B : Finset Word := Finset.univ.filter (fun x => decode o x ∈ A)
    have hReal : realization o B = A := by
      ext v
      obtain ⟨x, rfl⟩ := decode_surjective o v
      simp [SixCertificate.mem_realization, B]
    have hInd := six_percolating_eighteen_independent
      (fun v => ⟨5, by rw [hFull]; exact Set.mem_univ v⟩) hCard
    apply h B (by rwa [← SixCertificate.card_realization o, hReal])
    · intro x hx i hy
      have hxA : decode o x ∈ A := by simpa [B] using hx
      have hyA : decode o (flip x i) ∈ A := by simpa [B] using hy
      apply hInd _ hxA _ hyA
      simpa only [hDecode, SixCertificate.flip]
        using bits_flip_adj 6 x.val i.val i.isLt
    · rw [← hReal, SixCertificate.realization_rounds] at hFull
      exact Finset.eq_univ_of_forall fun x =>
        (SixCertificate.mem_realization o _ x).1 (hFull ▸ Set.mem_univ (decode o x))

end Hypercube.Time
