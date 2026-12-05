import PrescribedFace.Witness
import PrescribedFace.OneData
import PrescribedFace.Lower
namespace Hypercube.PrescribedFace
theorem upper1 (n : ℕ) : H 3 n 1 ≤ 1+(n+1)/2 := by
  suffices hh : Witness n 1 (1+(n+1)/2) (fun _ => True) from hh.upper
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n < 2
    · interval_cases n
      · exact witness_base Base3_0_1.works (by simp)
      · exact witness_base Base3_1_1.works (by simp)
    · obtain ⟨m,rfl⟩ : ∃ m, n = m+2 := ⟨n-2,by omega⟩
      have patch : Patch 2 1 1 (fun _ => True) := patch_base (paid := Cross3_2_1.paid) Cross3_2_1.fills (by simp)
      convert (ih m (by omega)).step patch using 1; omega
theorem upper2 (n : ℕ) : H 3 n 2 ≤ (2*n+9)/3 := by
  suffices hh : Witness n 2 ((2*n+9)/3) (fun _ => True) from hh.upper
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n < 3
    · interval_cases n
      · exact witness_base Base3_0_2.works (by simp)
      · exact witness_base Base3_1_2.works (by simp)
      · exact witness_base Base3_2_2.works (by simp)
    · obtain ⟨m,rfl⟩ : ∃ m, n = m+3 := ⟨n-3,by omega⟩
      have patch : Patch 3 2 2 (fun _ => True) := patch_base (paid := Cross3_3_2.paid) Cross3_3_2.fills (by simp)
      convert (ih m (by omega)).step patch using 1; omega
theorem upper4 (n : ℕ) : H 3 n 4 ≤ (4*n+16)/3 := by
  suffices hh : Witness n 4 ((4*n+16)/3) (fun _ => True) from hh.upper
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n < 3
    · interval_cases n
      · exact witness_base Base3_0_4.works (by simp)
      · exact witness_base Base3_1_4.works (by simp)
      · exact witness_base Base3_2_4.works (by simp)
    · obtain ⟨m,rfl⟩ : ∃ m, n = m+3 := ⟨n-3,by omega⟩
      have patch : Patch 3 4 4 (fun _ => True) := patch_base (paid := Cross3_3_4.paid) Cross3_3_4.fills (by simp)
      convert (ih m (by omega)).step patch using 1; omega
theorem upper5 (n : ℕ) : H 3 n 5 ≤ (5*n+22)/3 := by
  suffices hh : Witness n 5 ((5*n+22)/3) (fun _ => True) from hh.upper
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n < 3
    · interval_cases n
      · exact witness_base Base3_0_5.works (by simp)
      · exact witness_base Base3_1_5.works (by simp)
      · exact witness_base Base3_2_5.works (by simp)
    · obtain ⟨m,rfl⟩ : ∃ m, n = m+3 := ⟨n-3,by omega⟩
      have patch : Patch 3 5 5 (fun _ => True) := patch_base (paid := Cross3_3_5.paid) Cross3_3_5.fills (by simp)
      convert (ih m (by omega)).step patch using 1; omega

theorem three_far (n : ℕ) (hn : n ≠ 1) : Witness n 3 (n+3) (fun z => 2 ≤ Weight z) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases sm : n < 4
    · interval_cases n
      · exact witness_base Base3_0_3.works (by decide)
      · contradiction
      · have base : Witness 0 3 3 (fun z => 2 ≤ Weight z) := witness_base Base3_0_3.works (by decide)
        exact base.step (b := 2) (patch_base (h := 2) (paid := Cross3_2_3.paid) Cross3_2_3.fills (by decide))
      · exact witness_base Base3_3_3.works (by decide)
    · obtain ⟨m,rfl⟩ : ∃ m, n = m+2 := ⟨n-2,by omega⟩
      have base := ih m (by omega) (by omega)
      have patch : Patch 2 3 2 (fun z => 2 ≤ Weight z) := patch_base (h := 2) (paid := Cross3_2_3.paid) Cross3_2_3.fills (by decide)
      exact base.step patch

theorem outerWeight_join (p : Vertex n × Vertex k) :
    outerWeight n k (join n k p) = Weight p.2 := by
  classical
  let e : Fin k ↪ Fin (n+k) := ⟨Fin.natAdd n,fun a b eq => Fin.ext (by have := congrArg Fin.val eq; simp at this; omega)⟩
  have he : (Finset.univ.filter (fun i : Fin (n+k) => n ≤ i.val ∧ join n k p i = true)) =
      (Finset.univ.filter (fun i => p.2 i = true)).map e := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map]
    constructor
    · rintro ⟨hi,hp⟩
      let j : Fin k := ⟨i.val-n,by omega⟩
      have hh : e j = i := Fin.ext (by change n+(i.val-n) = i.val; omega)
      refine ⟨j,?_,hh⟩
      rw [←hh] at hp
      exact (Fin.append_right p.1 p.2 j) ▸ hp
    · rintro ⟨j,h,rfl⟩
      exact ⟨Nat.le_add_right _ _,(Fin.append_right p.1 p.2 j).trans h⟩
  unfold outerWeight Weight
  rw [he,Finset.card_map]

theorem far_placement (n : ℕ) (hn : 2 ≤ n) : ∃ A, Works 3 n 3 A ∧ A.ncard = n+3 ∧ ∀ v ∈ A, 2 ≤ outerWeight n 3 v := by
  classical
  obtain ⟨S,hs,hc,hz⟩ := three_far n (by omega)
  let A := S.map (join n 3).toEmbedding
  have weights : ∀ v ∈ A, 2 ≤ outerWeight n 3 v := by
    rintro _ hv
    obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp hv
    exact (outerWeight_join p).symm ▸ hz p hp
  have good : Works 3 n 3 A := by
    constructor
    · apply Set.disjoint_left.mpr
      rintro _ hv hf
      obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp hv
      have h := hz p hp
      rw [(join_face p).1 hf] at h
      simp [Weight,zeroV] at h
    · apply fills_iff_percolates.mp
      apply map_fills (join n 3) (fun _ _ => join_edge.mp) _ hs
      intro p hp
      exact hp.elim (fun h => Or.inl ((join_face p).2 h))
        (fun h => Or.inr (Finset.mem_map.mpr ⟨p,h,rfl⟩))
  refine ⟨A,good,?_,weights⟩
  have lo := (three_lower n 3).trans (H_le good)
  rw [Set.ncard_coe_finset] at lo ⊢
  simp only [A,Finset.card_map] at lo ⊢
  omega
end Hypercube.PrescribedFace
