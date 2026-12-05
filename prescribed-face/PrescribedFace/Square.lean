import PrescribedFace.SquareData
/-! If just fourteen vertices were infected initially, the two halves would attain
the respective bounds six and eight. The cross-half certificates exclude each such pair. -/
namespace Hypercube.PrescribedFace.Square
theorem mask_bound (c : Mask) (hf : c &&& 15 = 15)
    (hits : ∀ b, valid b = true → (c &&& b != 0) = true) : 15 ≤ c.cpop.toNat := by
  let a := c.extractLsb' 16 16
  let b := c.extractLsb' 0 16
  have eqn : a ++ b = c := BitVec.extractLsb'_append_extractLsb'
  rw [← eqn] at hf hits ⊢
  have force : b &&& 15 = 15 := by
    change (a ++ b) &&& (0#16 ++ 15#16) = (0#16 ++ 15#16) at hf
    rw [BitVec.and_append, BitVec.and_zero] at hf
    rw [show (15 : Half) = 15#16 by decide]
    simpa only [BitVec.extractLsb'_append_eq_right] using congrArg (BitVec.extractLsb' 0 16) hf
  have hHigh : misses highPool a = false := by
    by_contra! h
    obtain ⟨u,hu,he⟩ := List.any_eq_true.mp (show misses highPool a = true by simpa using h)
    have hh := hits _ (List.all_eq_true.mp highValid u hu)
    rw [BitVec.and_append, beq_iff_eq.mp he, BitVec.and_zero] at hh
    exact Bool.noConfusion (show false = true from hh)
  have hLow : misses lowPool b = false := by
    by_contra! h
    obtain ⟨u,hu,he⟩ := List.any_eq_true.mp (show misses lowPool b = true by simpa using h)
    have hh := hits _ (List.all_eq_true.mp lowValid u hu)
    rw [BitVec.and_append, beq_iff_eq.mp he, BitVec.and_zero] at hh
    exact Bool.noConfusion (show false = true from hh)
  have ha := highClass a hHigh
  have hb := lowClass b force hLow
  rw [BitVec.toNat_cpop_append]
  by_contra! bad
  have ma := ha.2 (by omega)
  have mb := hb.2 (by omega)
  obtain ⟨u,hu,he⟩ := List.any_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp crossCheck a ma) b mb)
  have hh := hits u (List.all_eq_true.mp crossValid u hu)
  simp [beq_iff_eq.mp he] at hh

theorem lower : 11 ≤ H 4 2 3 := by
  obtain ⟨A,hw,ha⟩ := H_attained 4 2 3
  let S := face 2 3 ∪ A
  have hf : Five.pack S &&& 15 = 15 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    by_cases h : i < 4
    · have hbit := (Five.pack_spec S i hi).2 (Or.inl ((mem_face_iff hi).2 h))
      simp [BitVec.getLsbD_and,hbit]
    · have hn : (15#32).getLsbD i = false := by
        exact Nat.testBit_lt_two_pow ((by decide : 15 < 2^4).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [BitVec.getLsbD_and,hn]
  have hm := (mask_bound _ hf (Five.hits S hw.2)).trans (Five.pack_card S)
  have fcard : (face 2 3).ncard ≤ 4 := by
    have sub : face 2 3 ⊆ ((Finset.range 4).image (bits 5) : Finset _) := by
      rintro _ ⟨x,h,rfl⟩
      exact Finset.mem_image.mpr ⟨x,Finset.mem_range.mpr h,rfl⟩
    exact (Set.ncard_le_ncard sub).trans (by rw [Set.ncard_coe_finset]; exact Finset.card_image_le.trans (by decide))
  have hs : S.ncard ≤ (face 2 3).ncard + A.ncard := Set.ncard_union_le _ _
  omega
end Hypercube.PrescribedFace.Square
