import GTAll.Closure
import Mathlib.Tactic.Linarith

/- The centered cut and spectral expansion below adapt the project's N1 v3
   Completion.lean proof. The stable-set argument uses GT-ALL's exact size
   r/n and allows arbitrary positive thresholds. -/
namespace GTAll
open Finset Matrix
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
-- Laplacian spectral gap in variational form on mean-zero real vectors.
def RayleighGap (g : ℝ) : Prop :=
  ∀ x : V → ℝ, (∑ i, x i) = 0 →
    g * (∑ i, x i ^ 2) ≤ x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x)

private theorem centeredCut (s : Finset V) (g : ℝ) (gap : RayleighGap G g)
    (hV : 0 < Fintype.card V) :
    g * (s.card : ℝ) * (1 - s.card / (Fintype.card V : ℝ)) ≤
      ∑ i ∈ s, (((G.neighborFinset i) \ s).card : ℝ) := by
  classical
  let y : V → ℝ := fun i => if i ∈ s then 1 else 0
  let a : ℝ := s.card / (Fintype.card V : ℝ)
  have hn : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast hV.ne'
  have ha : (Fintype.card V : ℝ) * a = s.card := by dsimp [a]; field_simp
  have hy : ∑ i, y i = s.card := by simp [y]
  have hy2 : ∑ i, y i ^ 2 = s.card := by simp [y]
  have hzero : ∑ i, (y i - a) = 0 := by simp [sum_sub_distrib, hy, ha]
  have hh := gap (fun i => y i - a) hzero
  have hnorm : ∑ i, (y i - a)^2 = s.card * (1-a) := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, hy, hy2]
    simp
    nlinarith [congrArg (· * a) ha]
  rw [hnorm, ← mul_assoc] at hh
  let L := G.lapMatrix ℝ
  have hconst : L *ᵥ (fun _ => a) = 0 := by
    ext i
    simp [L, SimpleGraph.lapMatrix_mulVec_apply]
  have hlin : L *ᵥ (fun i => y i - a) = L *ᵥ y := by
    change L *ᵥ (y - fun _ => a) = _
    rw [Matrix.mulVec_sub, hconst, sub_zero]
  have hsym : Lᵀ = L := G.isSymm_lapMatrix
  have hor : (fun _ => a) ⬝ᵥ (L *ᵥ y) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hsym, hconst, zero_dotProduct]
  change _ ≤ (y - fun _ => a) ⬝ᵥ (L *ᵥ (fun i => y i - a)) at hh
  rw [hlin, sub_dotProduct, hor, sub_zero] at hh
  convert hh using 1
  unfold dotProduct
  simp only [y, ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, univ_inter]
  apply Finset.sum_congr rfl
  intro i hi
  simp [L, SimpleGraph.lapMatrix_mulVec_apply, y, hi, ← SimpleGraph.card_neighborFinset_eq_degree,
    Finset.card_sdiff, Finset.sum_boole, Finset.filter_mem_eq_inter, Nat.cast_sub
      (Finset.card_le_card (Finset.inter_subset_left : G.neighborFinset i ∩ s ⊆ _))]

  apply eq_sub_iff_add_eq.mpr
  exact_mod_cast Finset.card_sdiff_add_card_inter (G.neighborFinset i) s

omit [Fintype V] [DecidableEq V] in
theorem adjHermitian : (G.adjMatrix ℝ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact G.isSymm_adjMatrix

/-- Mathlib indexes the real eigenvalues with multiplicities, without sorting.
    One exceptional index and an upper bound on every remaining eigenvalue
    expresses the upper bound on the second largest eigenvalue. -/
theorem regular_gap (d : ℕ) (reg : ∀ i, G.degree i = d)
    (top : V) (bound : ℝ) (strict : bound < d)
    (spec : ∀ i ≠ top, (adjHermitian G).eigenvalues i ≤ bound) :
    RayleighGap G (d-bound) := by
  classical
  intro x hx
  let M := G.adjMatrix ℝ
  let B := (adjHermitian G).eigenvectorBasis
  let e (i : V) : V → ℝ := B i
  let lam := (adjHermitian G).eigenvalues
  let c (v : V → ℝ) (i : V) := e i ⬝ᵥ v
  have parseval (v w : V → ℝ) : ∑ i, c v i * c w i = v ⬝ᵥ w := by
    have hp := B.sum_inner_mul_inner ((WithLp.equiv 2 _).symm v) ((WithLp.equiv 2 _).symm w)
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Equiv.apply_symm_apply] at hp
    change ∑ i, (e i ⬝ᵥ v) * (w ⬝ᵥ e i) = w ⬝ᵥ v at hp
    rw [dotProduct_comm v w, ← hp]
    exact sum_congr rfl (fun i _ => congrArg ((c v i) * ·) (dotProduct_comm (e i) w))
  have symM : Mᵀ = M := G.isSymm_adjMatrix
  have diag (v : V → ℝ) (i : V) : c (M *ᵥ v) i = lam i * c v i := by
    change e i ⬝ᵥ M *ᵥ v = _
    rw [dotProduct_mulVec, ← mulVec_transpose, symM]
    have ei : M *ᵥ e i = lam i • e i := (adjHermitian G).mulVec_eigenvectorBasis i
    rw [ei, smul_dotProduct, smul_eq_mul]
  let u : V → ℝ := fun _ => 1
  have regular : M *ᵥ u = (d : ℝ) • u := by
    ext i
    simp [M, SimpleGraph.adjMatrix_mulVec_apply, u, reg]
  have vanish (i : V) (hi : i ≠ top) : c u i = 0 := by
    have h := diag u i
    rw [regular] at h
    change e i ⬝ᵥ ((d : ℝ) • u) = _ at h
    rw [dotProduct_smul, smul_eq_mul] at h
    have hn : (d : ℝ) ≠ lam i := by
      have hle := spec i hi
      change lam i ≤ bound at hle

      linarith
    exact (mul_eq_mul_right_iff.mp h).resolve_left hn
  have oneTerm (w : V → ℝ) : c u top * c w top = u ⬝ᵥ w := by
    rw [← parseval, Finset.sum_eq_single top]
    · intro b _ hb
      rw [vanish b hb, zero_mul]
    · simp
  have nonzero : c u top ≠ 0 := by
    have h := oneTerm u
    haveI : Nonempty V := ⟨top⟩
    have hn := Fintype.card_pos (α := V)
    intro hz
    rw [hz, zero_mul] at h
    have hcard : (0 : ℝ) = Fintype.card V := by simpa [u, dotProduct] using h
    exact (Nat.ne_of_gt hn) (by exact_mod_cast hcard.symm)
  have orth : c x top = 0 := by
    have h := oneTerm x
    simpa [u, dotProduct, hx, nonzero] using h
  have adjBound : x ⬝ᵥ M *ᵥ x ≤ bound * (x ⬝ᵥ x) := by
    rw [← parseval, ← parseval x x, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [diag]
    by_cases hi : i = top
    · simp [hi, orth]
    · have h := mul_le_mul_of_nonneg_right (spec i hi) (sq_nonneg (c x i))
      change lam i * _ ≤ _ at h
      nlinarith only [h]
  have degree : G.degMatrix ℝ *ᵥ x = (d : ℝ) • x := by
    ext i
    simp [SimpleGraph.degMatrix_mulVec_apply, reg]
  rw [SimpleGraph.lapMatrix, Matrix.sub_mulVec, dotProduct_sub, degree, dotProduct_smul,
    smul_eq_mul]
  change _ ≤ (d : ℝ) * (x ⬝ᵥ x) - x ⬝ᵥ (M *ᵥ x)
  simp only [pow_two]
  change (d-bound) * (x ⬝ᵥ x) ≤ _
  linarith


/-- The two-sided cut argument, with the residual bound and the actual
    maximum threshold from GT-ALL, Lemma fm-cut. The eigenvalue order indexes
    the given decreasing list λ₁,…,λₙ. -/
theorem regular_completion (hn : 2 ≤ Fintype.card V)
    (d : ℕ) (reg : ∀ i, G.degree i = d)
    (order : Fin (Fintype.card V) ≃ V)
    (sorted : Antitone (fun i => (adjHermitian G).eigenvalues (order i)))
    (R : V → ℕ) (positive : ∀ i, 0 < R i) (S : Finset V) (r : ℝ)
    (hr : ((closure G R S)ᶜ.card : ℝ) ≤ r) (hrn : r < Fintype.card V)
    (gap : ((Finset.univ.sup R : ℕ) : ℝ) - 1 <
      ((d:ℝ) - max ((adjHermitian G).eigenvalues (order ⟨1, by omega⟩))
        (-((adjHermitian G).eigenvalues (order ⟨Fintype.card V-1, by omega⟩)))) *
          (1-r/Fintype.card V)) :
    closure G R S = univ := by
  classical
  let first : Fin (Fintype.card V) := ⟨0,by omega⟩
  let second : Fin (Fintype.card V) := ⟨1,by omega⟩
  let last : Fin (Fintype.card V) := ⟨Fintype.card V-1,by omega⟩
  let bound := max ((adjHermitian G).eigenvalues (order second))
    (-((adjHermitian G).eigenvalues (order last)))
  let U := (closure G R S)ᶜ
  let N : ℝ := Fintype.card V
  let M : ℝ := U.card
  let cap : ℝ := (Finset.univ.sup R : ℕ)
  change cap-1 < ((d:ℝ)-bound)*(1-r/N) at gap
  have hN : 0 < N := by dsimp [N]; exact_mod_cast (show 0 < Fintype.card V by omega)
  have hcap : 1 ≤ cap := by
    have hh := (positive (order first)).trans_le (le_sup (f := R) (mem_univ _))
    dsimp [cap]
    exact_mod_cast (show 1 ≤ Finset.univ.sup R from hh)
  have hfactor : 0 < 1-r/N := sub_pos.mpr ((div_lt_one hN).mpr hrn)
  have hgap : 0 < (d:ℝ)-bound :=
    pos_of_mul_pos_left (lt_of_le_of_lt (sub_nonneg.mpr hcap) gap) hfactor.le
  have spec (i : V) (hi : i ≠ order first) : (adjHermitian G).eigenvalues i ≤ bound := by
    have h' : order.symm i ≠ first := by
      intro he
      apply hi
      rw [← he, order.apply_symm_apply]
    have hv : (order.symm i).val ≠ 0 := fun h => h' (Fin.ext h)
    have hle : second ≤ order.symm i := by change 1 ≤ (order.symm i).val; omega
    have hh := sorted hle
    simp only [order.apply_symm_apply] at hh
    exact hh.trans (le_max_left _ _)
  have lower := centeredCut G U _ (regular_gap G d reg _ bound (sub_pos.mp hgap) spec)
    (by omega)
  change ((d:ℝ)-bound)*M*(1-M/N) ≤ _ at lower
  have upper : ∑ i ∈ U, (((G.neighborFinset i) \ U).card : ℝ) ≤ M*(cap-1) := by
    calc
      _ ≤ ∑ _i ∈ U, (cap-1) := by
        apply sum_le_sum
        intro i hi
        have hni : i ∉ closure G R S := mem_compl.mp hi
        have hlt : ((G.neighborFinset i) ∩ closure G R S).card < R i := by
          apply Nat.lt_of_not_ge
          intro hit
          apply hni
          rw [← closure_fixed G R S]
          exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hit⟩)
        have hmax : R i ≤ Finset.univ.sup R := le_sup (mem_univ _)
        simp only [U, sdiff_eq, compl_compl]
        have hsucc : ((G.neighborFinset i) ∩ closure G R S).card + 1 ≤ Finset.univ.sup R :=
          hlt.trans_le hmax
        have hf : (((G.neighborFinset i) ∩ closure G R S).card : ℝ) + 1 ≤ cap := by
          dsimp [cap]
          exact_mod_cast hsucc
        change (((G.neighborFinset i) ∩ closure G R S).card : ℝ) ≤ cap-1
        linarith
      _ = _ := by simp [M, mul_sub]
  apply Classical.byContradiction
  intro h
  have ne : U ≠ ∅ := fun hz => h ((compl_eq_empty_iff _).mp hz)
  have hm : 0 < M := by dsimp [M]; exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr ne)
  have hh := (div_le_div_iff_of_pos_right hN).mpr hr
  change M/N ≤ r/N at hh
  have large := gap.trans_le (mul_le_mul_of_nonneg_left (sub_le_sub_left hh 1) hgap.le)
  have contradiction := mul_lt_mul_of_pos_left large hm
  nlinarith only [lower.trans upper, contradiction]

end GTAll
