import Hypercube.RankTime
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Antipodal substitution on the parameter space for polynomial labels. -/
namespace Hypercube.RankTime

open Polynomial Finset
noncomputable section

variable {d r : ℕ}

private def shiftedCoeff (c : Params d r) (s : Finset (Fin d)) : ℚ[X] :=
  ∑ u : Finset (Fin d),
    if s ⊆ u then (-1 : ℚ) ^ s.card • (factor (u \ s) * coeffP c u) else 0

private theorem shiftedCoeff_low (c : Params d r) (s : Finset (Fin d)) :
    shiftedCoeff c s ∈ degreeLT ℚ (r - s.card) := by
  classical
  apply (degreeLT ℚ (r - s.card)).sum_mem
  intro u _
  split_ifs with h
  · apply Submodule.smul_mem
    by_cases hz : coeffP c u = 0
    · simp [hz]
    have hdeg := mem_degreeLT.mp ((degreeLTEquiv ℚ (r - u.card)).symm (c u)).prop
    change (coeffP c u).degree < _ at hdeg
    have hu := (natDegree_lt_iff_degree_lt hz).mpr hdeg
    have hf : (factor (u \ s)).natDegree ≤ u.card - s.card := by
      simpa only [factor, natDegree_X_sub_C, Finset.sum_const, nsmul_eq_mul, Nat.cast_id,
        mul_one, card_sdiff_of_subset h] using
          natDegree_prod_le (u \ s) (fun i => (X : ℚ[X]) - C (i.val : ℚ))
    have hm : (factor (u \ s) * coeffP c u).natDegree ≤
        (factor (u \ s)).natDegree + (coeffP c u).natDegree := natDegree_mul_le
    rw [mem_degreeLT]
    have hs := card_le_card h
    have hN : (factor (u \ s) * coeffP c u).natDegree < r - s.card := by omega
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hN)
  · exact Submodule.zero_mem _

/-- Substitution of every Boolean coordinate by its complement. The coefficient on support
`s` receives contributions only from supersets of `s`. -/
def antipodalOperator (d r : ℕ) : Params d r →ₗ[ℚ] Params d r where
  toFun c s := degreeLTEquiv ℚ (r - s.card) ⟨shiftedCoeff c s, shiftedCoeff_low c s⟩
  map_add' c b := by
    funext s
    simp only [Pi.add_apply]
    rw [← map_add]
    congr 1
    apply Subtype.ext
    change shiftedCoeff (c + b) s = shiftedCoeff c s + shiftedCoeff b s
    unfold shiftedCoeff
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro u _
    by_cases h : s ⊆ u
    · simp [h, coeffP, mul_add, smul_add]
    · simp [h]
  map_smul' k c := by
    funext s
    simp only [Pi.smul_apply, RingHom.id_apply]
    rw [← map_smul]
    congr 1
    apply Subtype.ext
    change shiftedCoeff (k • c) s = k • shiftedCoeff c s
    unfold shiftedCoeff
    rw [Finset.smul_sum]
    apply sum_congr rfl
    intro u _
    by_cases h : s ⊆ u
    · simp [h, coeffP, smul_comm k]
    · simp [h]

private theorem coeffP_antipodal (c : Params d r) (s : Finset (Fin d)) :
    coeffP (antipodalOperator d r c) s = shiftedCoeff c s := by
  simp [antipodalOperator, coeffP]

private theorem term_antipodal (c : Params d r) (s : Finset (Fin d)) :
    term (antipodalOperator d r c) s =
      ∑ u : Finset (Fin d), if s ⊆ u then (-1 : ℚ) ^ s.card • term c u else 0 := by
  classical
  rw [term, coeffP_antipodal, shiftedCoeff, mul_sum]
  apply sum_congr rfl
  intro u _
  by_cases h : s ⊆ u
  · have hf : factor (u \ s) * factor s = factor u := by
      simpa only [factor] using (Finset.prod_sdiff h :
        (∏ i ∈ u \ s, ((X : ℚ[X]) - C (i.val : ℚ))) *
          (∏ i ∈ s, ((X : ℚ[X]) - C (i.val : ℚ))) = _)
    simp only [h, if_true, mul_smul_comm, term]
    rw [← mul_assoc, mul_comm (factor s) _, hf]
  · simp [h]

private theorem parity_sum (s : Finset (Fin d)) :
    (∑ u ∈ s.powerset, (-1 : ℚ) ^ u.card) = if s = ∅ then 1 else 0 := by
  classical
  simp_rw [← prod_const]
  rw [← prod_one_add]
  by_cases h : s = ∅
  · simp [h]
  · have hc : s.card ≠ 0 := by simpa using h
    simp [hc, h]

private theorem sum_shift_over_subsets (c : Params d r) (q u : Finset (Fin d)) :
    (∑ s ∈ q.powerset, if s ⊆ u then (-1 : ℚ) ^ s.card • term c u else 0) =
      if u ∈ qᶜ.powerset then term c u else 0 := by
  classical
  have he : (∑ s ∈ q.powerset, if s ⊆ u then (-1 : ℚ) ^ s.card • term c u else 0) =
      ∑ s ∈ (q ∩ u).powerset, (-1 : ℚ) ^ s.card • term c u := by
    calc
      _ = ∑ s ∈ (q ∩ u).powerset, if s ⊆ u then (-1 : ℚ) ^ s.card • term c u else 0 := by
        symm
        apply sum_subset (powerset_mono.mpr inter_subset_left)
        intro s hs hn
        rw [mem_powerset] at hs hn
        have hsu : ¬ s ⊆ u := fun h => hn (subset_inter hs h)
        simp [hsu]
      _ = _ := sum_congr rfl (fun s hs => if_pos ((mem_powerset.mp hs).trans inter_subset_right))
  rw [he, ← sum_smul, parity_sum]
  have h : q ∩ u = ∅ ↔ u ∈ qᶜ.powerset := by
    rw [← disjoint_iff_inter_eq_empty, mem_powerset, subset_compl_iff_disjoint_left]
  by_cases hu : u ∈ qᶜ.powerset
  · simp [hu, h.mpr hu]
  · simp [hu, mt h.mp hu]

/-- The operator complements the support used to evaluate a polynomial label. -/
theorem fieldP_antipodalOperator_compl (c : Params d r) (q : Finset (Fin d)) :
    fieldP (antipodalOperator d r c) q = fieldP c qᶜ := by
  classical
  simp only [fieldP, term_antipodal]
  rw [sum_comm]
  simp_rw [sum_shift_over_subsets, ← sum_filter]
  congr 1
  ext u
  simp

/-- At each vertex the transformed field reads the original label at its antipode. -/
theorem fieldP_antipodalOperator (c : Params d r) (x : Vertex d) :
    fieldP (antipodalOperator d r c) (support (fun _ => false) x) =
      fieldP c (support (fun _ => false) (fun i => !(x i))) := by
  rw [fieldP_antipodalOperator_compl]
  congr 1
  ext i
  cases h : x i <;> simp [support, h]

private abbrev ParameterIndex (d r : ℕ) := Σ s : Finset (Fin d), Fin (r - s.card)

private def curryParams (d r : ℕ) : (ParameterIndex d r → ℚ) ≃ₗ[ℚ] Params d r :=
  LinearEquiv.piCurry ℚ (fun _ _ => ℚ)

private theorem antipodal_diagonal (i : ParameterIndex d r) :
    let c := curryParams d r (Pi.single i (1 : ℚ))
    antipodalOperator d r c i.1 = (-1 : ℚ) ^ i.1.card • c i.1 := by
  classical
  let c := curryParams d r (Pi.single i (1 : ℚ))
  change degreeLTEquiv ℚ (r - i.1.card)
    ⟨shiftedCoeff c i.1, shiftedCoeff_low c i.1⟩ = (-1 : ℚ) ^ i.1.card • c i.1
  apply (degreeLTEquiv ℚ (r - i.1.card)).symm.injective
  simp only [LinearEquiv.symm_apply_apply, map_smul]
  apply Subtype.ext
  change shiftedCoeff c i.1 = (-1 : ℚ) ^ i.1.card • coeffP c i.1
  unfold shiftedCoeff
  rw [sum_eq_single i.1]
  · simp [factor]
  · intro u _ hne
    have hc : c u = 0 := by
      funext k
      change (Pi.single i (1 : ℚ) : ParameterIndex d r → ℚ) ⟨u, k⟩ = 0
      have hh : (⟨u, k⟩ : ParameterIndex d r) ≠ i :=
        fun he => hne (congrArg (fun z : ParameterIndex d r => z.1) he)
      simp [Pi.single, hh]
    simp [hc, coeffP]
  · simp

/-- The diagonal sign of the block indexed by a support of size `k` is
`(-1)^k`, with multiplicity `r - k`. -/
theorem trace_antipodalOperator (d r : ℕ) :
    LinearMap.trace ℚ (Params d r) (antipodalOperator d r) =
      ∑ s : Finset (Fin d), (r - s.card) • ((-1 : ℚ) ^ s.card) := by
  classical
  rw [← LinearMap.trace_conj' (antipodalOperator d r) (curryParams d r).symm]
  rw [LinearMap.trace_eq_matrix_trace ℚ (Pi.basisFun ℚ (ParameterIndex d r))]
  unfold Matrix.trace Matrix.diag
  simp only [LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr]
  calc
    _ = ∑ i : ParameterIndex d r, (-1 : ℚ) ^ i.1.card := by
      apply sum_congr rfl
      intro i _
      change antipodalOperator d r (curryParams d r (Pi.single i 1)) i.1 i.2 = _
      rw [antipodal_diagonal]
      change (-1 : ℚ) ^ i.1.card * (Pi.single i (1 : ℚ) : ParameterIndex d r → ℚ) i = _
      simp
    _ = _ := by
      rw [Fintype.sum_sigma]
      simp

/-- Group the diagonal entries by support size. -/
theorem trace_antipodal_by_size (d r : ℕ) :
    LinearMap.trace ℚ (Params d r) (antipodalOperator d r) =
      ∑ k ∈ Finset.range (d + 1), d.choose k • ((r - k) • ((-1 : ℚ) ^ k)) := by
  rw [trace_antipodalOperator]
  simpa only [powerset_univ, card_univ, Fintype.card_fin] using
    (Finset.sum_powerset_apply_card (fun k => (r - k) • ((-1 : ℚ) ^ k))
      (x := (Finset.univ : Finset (Fin d))))

theorem trace_antipodalOperator_six :
    LinearMap.trace ℚ (Params 6 4) (antipodalOperator 6 4) = -4 := by
  rw [trace_antipodal_by_size]
  norm_num [Finset.sum_range_succ, Nat.choose_succ_succ]

theorem trace_antipodalOperator_eleven :
    LinearMap.trace ℚ (Params 11 4) (antipodalOperator 11 4) = -84 := by
  rw [trace_antipodal_by_size]
  norm_num [Finset.sum_range_succ, Nat.choose_succ_succ]

end
end Hypercube.RankTime
