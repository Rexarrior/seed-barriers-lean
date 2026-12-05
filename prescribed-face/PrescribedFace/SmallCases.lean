import PrescribedFace.Square
import PrescribedFace.Barrier
import PrescribedFace.Lower
import PrescribedFace.FourBases
import PrescribedFace.ThreeBases
open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube
namespace Hypercube.PrescribedFace
theorem face_card_le (n k : ℕ) : (face n k).ncard ≤ 2^n := by
  have sub : face n k ⊆ ((Finset.range (2^n)).image (bits (n+k)) : Finset _) := by
    rintro _ ⟨x,h,rfl⟩
    exact Finset.mem_image.mpr ⟨x,Finset.mem_range.mpr h,rfl⟩
  apply (Set.ncard_le_ncard sub).trans
  rw [Set.ncard_coe_finset]
  exact Finset.card_image_le.trans (by simp)

theorem ordinary_le_face_add (r n k : ℕ) : m (hypercube (n+k)) r ≤ 2^n + H r n k := by
  obtain ⟨A,h,ha⟩ := H_attained r n k
  exact (minimum_le h.2).trans ((Set.ncard_union_le _ _).trans (ha ▸ Nat.add_le_add_right (face_card_le n k) _))

theorem four_zero : H 4 0 3 = 7 := by
  apply Nat.le_antisymm Base4_0_3.upper
  have h := ordinary_le_face_add 4 0 3
  change m (hypercube 3) 4 ≤ 1 + H 4 0 3 at h
  rw [small_exact 3 (by decide)] at h
  omega

theorem four_one : H 4 1 3 = 7 := Nat.le_antisymm Base4_1_3.upper (four_lower 1)
theorem four_two : H 4 2 3 = 11 := Nat.le_antisymm Base4_2_3.upper Square.lower

theorem three_exception : H 3 1 3 = 5 := by
  apply Nat.le_antisymm Base3_1_3.upper
  obtain ⟨A,hw,ha⟩ := H_attained 3 1 3
  let S := face 1 3 ∪ A
  let c := Barrier.pack S
  have hm : Square.misses Square.highPool c = false := by
    by_contra! h
    obtain ⟨b,hb,he⟩ := List.any_eq_true.mp (show Square.misses Square.highPool c = true by simpa using h)
    have ok : Square.highPool.all (Barrier.valid 4 3) = true := by decide +kernel
    have hh := Barrier.hits S hw.2 b (List.all_eq_true.mp ok b hb)
    change (c &&& b != 0) = true at hh
    simp [beq_iff_eq.mp he] at hh
  have h0 : c.getLsbD 0 = true := (Barrier.pack_spec S 0 (by decide)).2 (Or.inl ⟨0,by decide,rfl⟩)
  have h1 : c.getLsbD 1 = true := (Barrier.pack_spec S 1 (by decide)).2 (Or.inl ⟨1,by decide,rfl⟩)
  have card : 7 ≤ c.cpop.toNat := by
    by_contra! h
    have hg := (Square.highClass c hm).2 (by omega)
    have no : Square.highGood.all (fun v => !(v.getLsbD 0 && v.getLsbD 1)) = true := by decide
    have hh := List.all_eq_true.mp no c hg
    change (!(c.getLsbD 0 && c.getLsbD 1)) = true at hh
    rw [h0,h1] at hh
    contradiction
  have he := card.trans (Barrier.pack_card S)
  have hs : S.ncard ≤ (face 1 3).ncard + A.ncard := Set.ncard_union_le _ _
  have f := face_card_le 1 3
  omega
end Hypercube.PrescribedFace
