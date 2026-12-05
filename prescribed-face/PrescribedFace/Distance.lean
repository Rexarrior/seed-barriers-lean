import PrescribedFace.Basic
namespace Hypercube.PrescribedFace

/-- The number of coordinates in which two vertices differ. -/
def hamming {d : ℕ} (u v : Vertex d) : ℕ :=
  (Finset.univ.filter fun i => u i ≠ v i).card

/-- The exterior weight is exactly the minimum Hamming distance to the face. -/
theorem distance_to_face (n k : ℕ) (v : Vertex (n+k)) :
    IsLeast (hamming v '' face n k) (outerWeight n k v) := by
  constructor
  · let w : Vertex (n+k) := fun i => if n ≤ i.val then false else v i
    refine ⟨w,mem_face_coordinates.mpr (fun i hi => by simp [w,hi]),?_⟩
    unfold hamming outerWeight
    congr 1
    ext i
    by_cases h : n ≤ i.val <;> simp [w,h]
  · rintro _ ⟨w,hw,rfl⟩
    apply Finset.card_le_card
    intro i hi
    obtain ⟨hi,hv⟩ := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [hv,mem_face_coordinates.mp hw i hi]; decide⟩

end Hypercube.PrescribedFace
