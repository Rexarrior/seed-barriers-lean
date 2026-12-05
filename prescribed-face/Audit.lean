import PrescribedFace

open Hypercube.PrescribedFace

example : (∀ n k : ℕ, H 3 n k = match k with
  | 0 => 0
  | 1 => 1 + (n+1)/2
  | 2 => (2*n+9)/3
  | j+3 => if n = 1 ∧ j = 0 then 5 else ((j+3)*n+(j+3)*(j+6)/2+2)/3) ∧
  ∀ n : ℕ, 2 ≤ n → ∃ A, Works 3 n 3 A ∧ A.ncard = n+3 ∧ ∀ v ∈ A, 2 ≤ outerWeight n 3 v :=
  three

example : (∀ n : ℕ, 3 ≤ n →
    (19+9*n+3*n.choose 2+3)/4 ≤ H 4 n 3 ∧
    H 4 n 3 ≤ (19+9*n+3*n.choose 2+3)/4+1 ∧
    (n%8 ∈ ([0,3,4,5,6,7] : List ℕ) → H 4 n 3 = (19+9*n+3*n.choose 2+3)/4)) ∧
  H 4 0 3 = 7 ∧ H 4 1 3 = 7 ∧ H 4 2 3 = 11 := four

#print axioms Hypercube.PrescribedFace.three
#print axioms Hypercube.PrescribedFace.four
#print axioms Hypercube.PrescribedFace.three_exception
#print axioms Hypercube.PrescribedFace.four_two
#print axioms Hypercube.PrescribedFace.far_placement
#print axioms Hypercube.PrescribedFace.mem_face_coordinates
#print axioms Hypercube.PrescribedFace.H_attained
#print axioms Hypercube.PrescribedFace.distance_to_face
