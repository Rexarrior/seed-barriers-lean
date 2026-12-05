import PrescribedFace.Certificate
import Hypercube.Encoded
import Hypercube.MarkedSeeds
namespace Hypercube.PrescribedFace
open Marked
theorem marked_upper {n : ℕ} {p : List ℕ} (h : MarkedBase n p) :
    H 4 n 3 ≤ p.length := by
  let A := paidSet n 3 p
  apply (H_le (A := (A : Set _)) ?_).trans
  · rw [Set.ncard_coe_finset]
    exact Finset.card_image_le.trans (List.toFinset_card_le p)
  · constructor
    · apply Set.disjoint_left.mpr
      rintro _ hs hf
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hs
      have hh := h.2.2.1 x (List.mem_toFinset.mp hx)
      exact (Nat.not_lt.mpr hh.1) ((mem_face_iff hh.2).1 hf)
    · intro v
      obtain ⟨x,rfl⟩ := bits_surj (n+3) v
      apply encoded_eventually _ (h.2.2.2.2 x x.isLt)
      intro y hy hs
      simp [markedSeed] at hs
      exact hs.elim (fun f => Or.inl ((mem_face_iff hy).2 f))
        (fun m => Or.inr (Finset.mem_image.mpr ⟨y,List.mem_toFinset.mpr m,rfl⟩))
theorem base4_even : H 4 4 3 ≤ 19 := marked_upper marked4
theorem base6_even : H 4 6 3 ≤ 30 := marked_upper marked6
theorem base8_even : H 4 8 3 ≤ 44 := marked_upper marked8
theorem base10_even : H 4 10 3 ≤ 62 := marked_upper marked10
end Hypercube.PrescribedFace
