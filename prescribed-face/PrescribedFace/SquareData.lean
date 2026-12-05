import PrescribedFace.SquareChecks
namespace Hypercube.PrescribedFace.Square
theorem highClass (v : Half) (hm : misses highPool v = false) :
    6 ≤ v.cpop.toNat ∧ (v.cpop.toNat ≤ 6 → v ∈ highGood) := by
  have hall := highChecked
  have hv := Marked.block_sound hall v.toNat (Nat.zero_le _) (by exact v.isLt)
  simp [highTest,hm] at hv
  rcases hv with h | ⟨h,hg⟩
  · exact ⟨by omega,by omega⟩
  · exact ⟨h.ge,fun _ => hg⟩
theorem lowClass (v : Half) (hf : v &&& 15 = 15) (hm : misses lowPool v = false) :
    8 ≤ v.cpop.toNat ∧ (v.cpop.toNat ≤ 8 → v ∈ lowGood) := by
  have hall := lowChecked
  have hv := Marked.block_sound hall v.toNat (Nat.zero_le _) (by exact v.isLt)
  simp only [lowTest,BitVec.ofNat_toNat,BitVec.setWidth_eq] at hv
  rw [hf,hm] at hv
  simp at hv
  rcases hv with h | ⟨h,hg⟩
  · exact ⟨by omega,by omega⟩
  · exact ⟨h.ge,fun _ => hg⟩
end Hypercube.PrescribedFace.Square
