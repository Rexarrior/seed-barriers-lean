import Hypercube.Alignment
import Hypercube.Even
import Hypercube.Q9
import Hypercube.Small
import Hypercube.SyncTime

/-! A cardinality argument gives localization at radius eight through dimension ten. -/

namespace Hypercube.Time
open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube

noncomputable section

/-- Coordinatewise XOR taking the center `a` to the center `b`. -/
def translateCenters {d : ℕ} (a b : Vertex d) : Vertex d ≃ Vertex d :=
  Alignment.change (Equiv.refl _) (fun i => xor (a i) (b i))

private theorem translateCenters_adj_iff {d : ℕ} (a b x y : Vertex d) :
    (hypercube d).Adj (translateCenters a b x) (translateCenters a b y) ↔
      (hypercube d).Adj x y := by
  constructor
  · intro h
    simpa [translateCenters] using Alignment.change_back_adj
      (Equiv.refl (Fin d)) (fun i => xor (a i) (b i)) h
  · exact Alignment.change_adj _ _

theorem translateCenters_ncard {d : ℕ} (a b : Vertex d) (A : Set (Vertex d)) :
    ((translateCenters a b) ⁻¹' A).ncard = A.ncard :=
  Set.ncard_preimage_of_injective_subset_range (translateCenters a b).injective
    (by rw [(translateCenters a b).surjective.range_eq]; exact Set.subset_univ _)

/-- Translation commutes with every round of the original bootstrap process. -/
theorem infectIter_translateCenters {d : ℕ} (a b : Vertex d)
    (r : ℕ) (A : Set (Vertex d)) (n : ℕ) :
    infectIter (hypercube d) r ((translateCenters a b) ⁻¹' A) n =
      (translateCenters a b) ⁻¹' infectIter (hypercube d) r A n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      let e := translateCenters a b
      let B := infectIter (hypercube d) r A n
      change infectStep _ _ (infectIter (hypercube d) r (e ⁻¹' A) n) =
        e ⁻¹' infectStep _ _ B
      rw [ih]
      ext x
      have hN : (hypercube d).neighborSet x ∩ (e ⁻¹' B) =
          e ⁻¹' ((hypercube d).neighborSet (e x) ∩ B) := by
        ext y
        change ((hypercube d).Adj x y ∧ e y ∈ B) ↔
          ((hypercube d).Adj (e x) (e y) ∧ e y ∈ B)
        rw [translateCenters_adj_iff]
      change (e x ∈ B ∨ r ≤ ((hypercube d).neighborSet x ∩ (e ⁻¹' B)).ncard) ↔
        (e x ∈ B ∨ r ≤ ((hypercube d).neighborSet (e x) ∩ B).ncard)
      rw [hN, translateCenters_ncard]

theorem time_translateCenters {d : ℕ} (a b : Vertex d) (A : Set (Vertex d)) :
    time ((translateCenters a b) ⁻¹' A) = time A := by
  unfold time
  apply iInf_congr
  intro n
  rw [infectIter_translateCenters]
  have h : ((translateCenters a b) ⁻¹' infectIter (hypercube d) 4 A n = Set.univ) ↔
      infectIter (hypercube d) 4 A n = Set.univ := by
    constructor
    · intro he
      apply Set.eq_univ_of_forall
      intro x
      obtain ⟨y, rfl⟩ := (translateCenters a b).surjective x
      change y ∈ (translateCenters a b) ⁻¹' infectIter (hypercube d) 4 A n
      rw [he]
      exact Set.mem_univ _
    · intro he
      rw [he, Set.preimage_univ]
  simp only [h]

theorem dist_translateCenters {d : ℕ} (a b x y : Vertex d) :
    dist (translateCenters a b x) (translateCenters a b y) = dist x y := by
  unfold dist
  congr 1
  ext i
  simp [translateCenters, Alignment.change]

theorem translateCenters_center {d : ℕ} (a b : Vertex d) :
    translateCenters a b a = b := by
  funext i
  have h : ∀ (u v : Bool), xor u (xor u v) = v := by decide
  exact h (a i) (b i)

private def antipode {d : ℕ} (a : Vertex d) : Vertex d := fun i => !a i

private theorem dist_antipode_add {d : ℕ} (x a : Vertex d) :
    dist x (antipode a) + dist x a = d := by
  classical
  have h : (fun i => x i ≠ antipode a i) = (fun i => ¬ x i ≠ a i) := by
    funext i
    apply propext
    unfold antipode
    exact (by decide : ∀ (u v : Bool), (u ≠ !v) ↔ ¬ u ≠ v) (x i) (a i)
  unfold dist
  simp only [h, add_comm]
  simpa only [Fintype.card_fin, Finset.card_univ] using
    Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin d))) (p := fun i => x i ≠ a i)

private def nearOne {d : ℕ} (a : Vertex d) : Finset (Vertex d) :=
  insert a (Finset.univ.image (flip a))

private theorem mem_nearOne {d : ℕ} {a x : Vertex d} (h : dist a x ≤ 1) : x ∈ nearOne a := by
  classical
  by_cases e : x = a
  · simp [nearOne, e]
  · have hd : ∃ i, a i ≠ x i := by
      by_contra! hEq
      exact e (funext fun i => (hEq i).symm)
    obtain ⟨i, hi⟩ := hd
    let D : Finset (Fin d) := Finset.univ.filter (fun j => a j ≠ x j)
    have hiD : i ∈ D := by simp [D, hi]
    have hD : {i} = D := by
      apply Finset.eq_of_subset_of_card_le (s := {i})
      · simpa using hiD
      · simpa [D, dist] using h
    have hdiff : DiffOne a x := by
      refine ⟨i, hi, fun j hj => ?_⟩
      by_contra hn
      have hjD : j ∈ D := by simp [D, hn]
      exact hj (by simpa [← hD] using hjD)
    obtain ⟨j, rfl⟩ := eq_flip hdiff
    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j))

private theorem card_nearOne_le {d : ℕ} (a : Vertex d) :
    (nearOne a).card ≤ d + 1 := by
  unfold nearOne
  refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  exact Finset.card_image_le.trans (by simp)

private theorem exists_far_center {d : ℕ} (A : Set (Vertex d))
    (h : A.ncard * (d + 1) < 2 ^ d) : ∃ c : Vertex d, ∀ x ∈ A, 1 < dist x c := by
  classical
  let S := (Set.toFinite A).toFinset
  let covered := S.biUnion nearOne
  have hc : covered.card ≤ A.ncard * (d + 1) := by
    calc
      covered.card ≤ ∑ a ∈ S, (nearOne a).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ S, (d + 1) := Finset.sum_le_sum (fun a _ => card_nearOne_le a)
      _ = A.ncard * (d + 1) := by simp [S, Set.ncard_eq_toFinset_card']
  have hproper : covered ≠ Finset.univ := by
    intro he
    rw [he, Finset.card_univ] at hc
    simp at hc
    omega
  obtain ⟨c, hnc⟩ : ∃ c : Vertex d, c ∉ covered := by
    by_contra! hAll
    exact hproper (Finset.eq_univ_of_forall hAll)
  refine ⟨c, fun x hx => ?_⟩
  apply lt_of_not_ge
  intro hxc
  exact hnc (Finset.mem_biUnion.mpr ⟨x, by simpa [S] using hx, mem_nearOne hxc⟩)

/-- Every set of minimum cardinality in dimensions at most ten fits in some radius-eight ball. -/
theorem exists_radius_eight_center {d : ℕ} (hd : d ≤ 10)
    (A : Set (Vertex d)) (hA : A.ncard = m (hypercube d) 4) :
    ∃ c : Vertex d, ∀ x ∈ A, dist x c ≤ 8 := by
  by_cases h8 : d ≤ 8
  · refine ⟨fun _ => false, fun x _ => ?_⟩
    have := dist_antipode_add x (fun _ => false)
    omega
  have hd' : d = 9 ∨ d = 10 := by omega
  rcases hd' with rfl | rfl
  · have hsmall : A.ncard < (Set.univ : Set (Vertex 9)).ncard := by
      rw [hA, Set.ncard_univ, Nat.card_eq_fintype_card]
      exact upper_9.trans_lt (by simp)
    have hproper : A ≠ Set.univ := fun he => by simp [he] at hsmall
    obtain ⟨c, hc⟩ : ∃ c : Vertex 9, c ∉ A := by
      by_contra! h
      exact hproper (Set.eq_univ_of_forall h)
    refine ⟨antipode c, fun x hx => ?_⟩
    have hp : 0 < dist x c := by
      obtain ⟨i, hi⟩ : ∃ i, x i ≠ c i := by
        by_contra! h
        exact hc (funext h ▸ hx)
      exact Finset.card_pos.mpr ⟨i, by simp [hi]⟩
    have := dist_antipode_add x c
    omega
  · have hsmall : A.ncard * (10 + 1) < 2 ^ 10 := by
      rw [hA]
      have hbudget : m (hypercube 10) 4 ≤ 61 := Even.upper 10 (by decide) (by decide)
      exact (Nat.mul_le_mul_right (10 + 1) hbudget).trans_lt (by decide)
    obtain ⟨c, hc⟩ := exists_far_center A hsmall
    refine ⟨antipode c, fun x hx => ?_⟩
    have := hc x hx
    have := dist_antipode_add x c
    omega

/-- Through dimension ten the radius-eight time optimum equals the unrestricted optimum. -/
theorem tR_eight_eq_t_of_le_ten {d : ℕ} (hd : d ≤ 10) (o : Vertex d) :
    tR d 8 o = t d := by
  apply le_antisymm _ (t_le_tR d 8 o)
  apply le_iInf
  intro A
  apply le_iInf
  intro hA
  obtain ⟨c, hc⟩ := exists_radius_eight_center hd A hA
  rw [← time_translateCenters o c A]
  apply tR_le
  · simpa only [translateCenters_ncard] using hA
  · intro x hx
    rw [← dist_translateCenters o c x o, translateCenters_center]
    exact hc _ hx

end
end Hypercube.Time
