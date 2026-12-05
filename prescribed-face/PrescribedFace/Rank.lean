import PrescribedFace.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! The Morrison–Noel parameter count via squarefree coordinate monomials.
The coefficient on support `s` has the compulsory factor `factor s`. -/
namespace Hypercube.PrescribedFace.Rank
open Polynomial Finset
open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube
noncomputable section
open scoped Classical
variable {d r : ℕ}
abbrev Vertex (d : ℕ) := Fin d → Bool
abbrev Params (r d : ℕ) := (s : Finset (Fin d)) → (Fin (r - s.card) → ℚ)
private def factor (s : Finset (Fin d)) : ℚ[X] := ∏ i ∈ s, (X - C (i.val : ℚ))
private def coeffP (c : Params r d) (s : Finset (Fin d)) : ℚ[X] :=
  ((degreeLTEquiv ℚ (r - s.card)).symm (c s)).val
private def term (c : Params r d) (s : Finset (Fin d)) : ℚ[X] := factor s * coeffP c s
private def fieldP (c : Params r d) (s : Finset (Fin d)) : ℚ[X] := ∑ t ∈ s.powerset, term c t
private def support (x : Vertex d) := univ.filter (fun i => x i = true)
private theorem term_low (c : Params r d) (s : Finset (Fin d)) : term c s ∈ degreeLT ℚ r := by
  have h := mem_degreeLT.mp ((degreeLTEquiv ℚ (r-s.card)).symm (c s)).prop
  change (coeffP c s).degree < _ at h
  by_cases hz : coeffP c s = 0
  · simp [term,hz]
  rw [← natDegree_lt_iff_degree_lt hz] at h
  have ha : (factor s).natDegree ≤ s.card := by
    simpa only [factor, natDegree_X_sub_C, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] using (natDegree_prod_le s (fun (i : Fin d) => (X : ℚ[X]) - C (i.val : ℚ)))
  have hb : (factor s * coeffP c s).natDegree ≤ (factor s).natDegree + (coeffP c s).natDegree := natDegree_mul_le
  by_cases ht : term c s = 0
  · simp [ht]
  rw [mem_degreeLT]
  rw [← natDegree_lt_iff_degree_lt ht]
  unfold term
  omega
private theorem field_low (c : Params r d) (s : Finset (Fin d)) : fieldP c s ∈ degreeLT ℚ r :=
  (degreeLT ℚ r).sum_mem fun t _ => term_low c t

private theorem recover (c : Params r d) (h : ∀ s, fieldP c s = 0) : c = 0 := by
  classical
  funext s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have he : term c s = 0 := by
      have hh := h s
      unfold fieldP at hh
      rw [Finset.sum_eq_single s] at hh
      · exact hh
      · intro t hts ht
        have hi := ih t (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hts,ht⟩)
        simp [term,coeffP,hi]
      · simp
    have hf : factor s ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => X_sub_C_ne_zero _)
    have hz := (mul_eq_zero.mp he).resolve_left hf
    have hh : (degreeLTEquiv ℚ (r - s.card)).symm (c s) = 0 := Subtype.ext hz
    exact (degreeLTEquiv ℚ (r - s.card)).symm.injective (by simpa using hh)
private theorem eval_insert (c : Params r d) (s : Finset (Fin d)) (i : Fin d) (hi : i ∉ s) :
    (fieldP c (insert i s)).eval (i.val : ℚ) = (fieldP c s).eval (i.val : ℚ) := by
  rw [fieldP, sum_powerset_insert hi, eval_add, eval_finsetSum]
  suffices hh : ∀ t ∈ s.powerset, (term c (insert i t)).eval (i.val : ℚ) = 0 by
    simp [Finset.sum_eq_zero hh, fieldP, eval_finsetSum]
  intro t ht
  have hnot : i ∉ t := fun hit => hi (mem_powerset.mp ht hit)
  simp [term, factor, Finset.prod_insert hnot]

private theorem eval_erase (c : Params r d) (s : Finset (Fin d)) (i : Fin d) :
    (fieldP c s).eval (i.val : ℚ) = (fieldP c (s.erase i)).eval (i.val : ℚ) := by
  by_cases hi : i ∈ s
  · simpa [hi] using eval_insert c (s.erase i) i (Finset.notMem_erase i s)
  · simp [hi]

private theorem direction {x y : Vertex d} (h : (hypercube d).Adj x y) : DiffOne x y := by
  obtain ⟨_, hxy | hyx⟩ := h
  · exact hxy
  · obtain ⟨i,hi,hj⟩ := hyx
    exact ⟨i,Ne.symm hi,fun j hj' => (hj j hj').symm⟩

private theorem propagate (c : Params r d) {x : Vertex d} {A : Set (Vertex d)}
    (ha : ∀ y ∈ A, fieldP c (support y) = 0)
    (hx : r ≤ ((hypercube d).neighborSet x ∩ A).ncard) : fieldP c (support x) = 0 := by
  classical
  let N := (hypercube d).neighborSet x ∩ A
  have spec (y : N) := direction y.property.1
  let dir (y : N) : Fin d := (spec y).choose
  have hd (y : N) : x (dir y) ≠ y.val (dir y) ∧ ∀ j, j ≠ dir y → x j = y.val j :=
    (spec y).choose_spec
  have inj : Function.Injective dir := by
    intro a b hab
    apply Subtype.ext
    funext j
    by_cases hj : j = dir a
    · have h1 := (hd a).1
      have h2 := (hd b).1
      rw [←hab] at h2
      subst j
      have hb (u v w : Bool) (hv : u ≠ v) (hw : u ≠ w) : v = w := by
        cases u <;> cases v <;> cases w <;> simp_all
      exact hb _ _ _ h1 h2
    · exact ((hd a).2 j hj).symm.trans ((hd b).2 j (hab ▸ hj))
  by_contra hn
  apply hn
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f := fun y : N => ((dir y).val : ℚ))
  · intro a b h
    apply inj
    apply Fin.ext
    change ((dir a).val : ℚ) = ((dir b).val : ℚ) at h
    exact_mod_cast h
  · intro y
    have he : (support x).erase (dir y) = (support y.val).erase (dir y) := by
      ext j
      by_cases hj : j = dir y
      · simp [hj]
      · simp [support,hj,(hd y).2 j hj]
    rw [eval_erase c (support x) (dir y), he, ← eval_erase, ha y.val y.property.2, eval_zero]
  · have hl := (natDegree_lt_iff_degree_lt hn).mpr (mem_degreeLT.mp (field_low c (support x)))
    apply hl.trans_le
    simpa only [N,Set.fintypeCard_eq_ncard] using hx

private theorem agree (c : Params r d) {x y : Vertex d} (h : (hypercube d).Adj x y) :
    ∃ i : Fin d, (fieldP c (support x)).eval (i.val : ℚ) = (fieldP c (support y)).eval (i.val : ℚ) := by
  obtain ⟨i,_,he⟩ := direction h
  refine ⟨i,?_⟩
  have hh : (support x).erase i = (support y).erase i := by
    ext j
    by_cases hj : j = i
    · simp [hj]
    · simp [support,hj,he j hj]
  rw [eval_erase c (support x) i, hh, ← eval_erase]

def outer (n : ℕ) (s : Finset (Fin d)) : Prop := ∃ i ∈ s, n ≤ i.val
instance (n : ℕ) (s : Finset (Fin d)) : Decidable (outer n s) := by unfold outer; infer_instance

abbrev Exterior (r n d : ℕ) := (s : {s : Finset (Fin d) // outer n s}) → Fin (r-s.val.card) → ℚ

private def extend (c : Exterior r n d) : Params r d :=
  fun s => if h : outer n s then c ⟨s,h⟩ else 0

private theorem zero_on_face {n k : ℕ} (c : Exterior r n (n+k)) {v} (h : v ∈ face n k) :
    fieldP (extend c) (support v) = 0 := by
  apply Finset.sum_eq_zero
  intro t ht
  have no : ¬outer n t := by
    rintro ⟨i,hi,hle⟩
    have hu := (mem_filter.mp (mem_powerset.mp ht hi : i ∈ support v)).2
    simpa [mem_face_coordinates.mp h i hle] using hu
  simp [term,coeffP,extend,no]

/-- At each boundary seed one of the r roots can be supplied by the face. -/
private def sample (A : Set (Vertex (n+k))) (B : Finset (Vertex (n+k))) :
    Exterior r n (n+k) →ₗ[ℚ] ((v : A) → Fin (r - (if v.val ∈ B then 1 else 0)) → ℚ) where
  toFun c v j := (fieldP (extend c) (support v.val)).eval ((n+k+j.val : ℕ) : ℚ)
  map_add' c b := by
    funext v j
    have add (s : Finset (Fin (n+k))) : extend (c+b) s = extend c s + extend b s := by
      by_cases h : outer n s <;> simp [extend,h]
    simp [fieldP,term,coeffP,add,mul_add,Finset.sum_add_distrib]
  map_smul' q c := by
    funext v j
    have smul (s : Finset (Fin (n+k))) : extend (q • c) s = q • extend c s := by
      by_cases h : outer n s <;> simp [extend,h]
    simp [fieldP,term,coeffP,smul, ← Finset.smul_sum, Polynomial.eval_smul]

private theorem sample_inj {A : Set (Vertex (n+k))} {B : Finset (Vertex (n+k))}
    (hr : 0 < r) (ha : Works r n k A)
    (link : ∀ v ∈ B, ∃ w ∈ face n k, (hypercube (n+k)).Adj v w) :
    Function.Injective (sample (r := r) A B) := by
  classical
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro c hc
  change sample A B c = 0 at hc
  have seeds (v : Vertex (n+k)) (hv : v ∈ A) : fieldP (extend c) (support v) = 0 := by
    let P := fieldP (extend c) (support v)
    have hroots (j : Fin (r - (if v ∈ B then 1 else 0))) : P.eval ((n+k+j.val : ℕ) : ℚ) = 0 :=
      congrFun (congrFun hc (⟨v,hv⟩ : A)) j
    by_contra hn
    have degree : P.natDegree < r :=
      (natDegree_lt_iff_degree_lt hn).mpr (mem_degreeLT.mp (field_low _ _))
    apply hn
    by_cases hb : v ∈ B
    · obtain ⟨w,hw,hadj⟩ := link v hb
      obtain ⟨i,hi⟩ := agree (extend c) hadj
      rw [zero_on_face c hw,eval_zero] at hi
      let f (j : Fin r) : ℚ := if j.val = 0 then i.val else (n+k+(j.val-1) : ℕ)
      apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P (f := f)
      · intro a b he
        apply Fin.ext
        have hI := i.isLt
        by_cases hA : a.val = 0 <;> by_cases hB : b.val = 0 <;>
          simp [f,hA,hB] at he <;> norm_cast at he <;> omega
      · intro j
        by_cases hJ : j.val = 0
        · simpa [f,hJ,P] using hi
        · simpa [f,hJ] using hroots ⟨j.val-1,by simp [hb]; omega⟩
      · simpa using degree
    · apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P (f := fun j : Fin r => ((n+k+j.val : ℕ) : ℚ))
      · intro a b he; apply Fin.ext; exact Nat.add_left_cancel (Nat.cast_injective (R := ℚ) he)
      · intro j; exact hroots ⟨j.val,by simpa [hb] using j.isLt⟩
      · simpa using degree
  have hz : ∀ t, ∀ v ∈ infectIter (hypercube (n+k)) r (face n k ∪ A) t, fieldP (extend c) (support v) = 0 := by
    intro t; induction t with
    | zero => intro v hv; exact hv.elim (zero_on_face c) (seeds v)
    | succ t ih => intro v hv; exact hv.elim (ih v) (propagate _ ih)
  have he : extend c = 0 := by
    apply recover
    intro s
    let v : Vertex (n+k) := fun i => decide (i ∈ s)
    obtain ⟨t,ht⟩ := ha.2 v
    simpa [support,v] using hz t v ht
  funext s
  simpa [extend,s.property] using congrFun he s.val

theorem dimension_bound {A : Set (Vertex (n+k))} {B : Finset (Vertex (n+k))}
    (hr : 0 < r) (ha : Works r n k A)
    (link : ∀ v ∈ B, ∃ w ∈ face n k, (hypercube (n+k)).Adj v w) :
    (∑ s : {s : Finset (Fin (n+k)) // outer n s}, (r-s.val.card)) ≤
    ∑ v : A, (r - if v.val ∈ B then 1 else 0) := by
  classical
  have h := LinearMap.finrank_le_finrank_of_injective (sample_inj hr ha link)
  change Module.finrank ℚ (Exterior r n (n+k)) ≤ Module.finrank ℚ ((v : A) → Fin (r - (if v.val ∈ B then 1 else 0)) → ℚ) at h
  unfold Exterior at h
  rw [Module.finrank_pi_fintype,Module.finrank_pi_fintype] at h
  simpa only [Module.finrank_pi,Fintype.card_fin] using h

end
end Hypercube.PrescribedFace.Rank
