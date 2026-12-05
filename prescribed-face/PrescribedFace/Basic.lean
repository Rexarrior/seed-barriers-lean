import Hypercube.Dynamics

open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube
namespace Hypercube.PrescribedFace

abbrev Vertex (d : ℕ) := Fin d → Bool

/-- The low n bits range freely and the high k bits vanish. -/
def face (n k : ℕ) : Set (Vertex (n+k)) :=
  {v | ∃ x < 2^n, bits (n+k) x = v}

theorem mem_face_iff {n k x : ℕ} (hx : x < 2^(n+k)) :
    bits (n+k) x ∈ face n k ↔ x < 2^n := by
  constructor
  · rintro ⟨y,hy,he⟩
    rwa [bits_inj (hy.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right n k))) hx he] at hy
  · exact fun h => ⟨x,h,rfl⟩

theorem mem_face_coordinates {n k : ℕ} {v : Vertex (n+k)} :
    v ∈ face n k ↔ ∀ i, n ≤ i.val → v i = false := by
  obtain ⟨x,rfl⟩ := bits_surj (n+k) v
  rw [mem_face_iff x.isLt]
  constructor
  · intro hx i hi
    exact Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide) hi))
  · intro h
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    by_cases hd : i < n+k
    · exact h ⟨i,hd⟩ hi
    · exact Nat.testBit_lt_two_pow (x.isLt.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))

def Works (r n k : ℕ) (A : Set (Vertex (n+k))) : Prop :=
  Disjoint A (face n k) ∧ Percolates (hypercube (n+k)) r (face n k ∪ A)

noncomputable def H (r n k : ℕ) : ℕ := sInf {c | ∃ A, Works r n k A ∧ A.ncard = c}

theorem H_le {r n k : ℕ} {A} (h : Works r n k A) : H r n k ≤ A.ncard :=
  Nat.sInf_le ⟨A,h,rfl⟩

theorem H_attained (r n k : ℕ) : ∃ A, Works r n k A ∧ A.ncard = H r n k := by
  apply Nat.sInf_mem (s := {c | ∃ A, Works r n k A ∧ A.ncard = c})
  refine ⟨_,(face n k)ᶜ, ⟨disjoint_compl_left,?_⟩,rfl⟩
  intro v
  exact ⟨0,by change v ∈ face n k ∪ (face n k)ᶜ; simp⟩

theorem H_zero_codim (r n : ℕ) : H r n 0 = 0 := by
  have hw : Works r n 0 ∅ := by
    refine ⟨Set.empty_disjoint _,fun v => ⟨0,Or.inl ?_⟩⟩
    obtain ⟨x,rfl⟩ := bits_surj n v
    exact ⟨x,x.isLt,rfl⟩
  simpa using H_le hw

def threeValue (n k : ℕ) := match k with
  | 0 => 0
  | 1 => 1 + (n+1)/2
  | 2 => (2*n+9)/3
  | k+3 => if n = 1 ∧ k = 0 then 5 else ((k+3)*n + (k+3)*(k+6)/2 + 2)/3

def L (n : ℕ) := (19 + 9*n + 3*n.choose 2 + 3)/4

def outerWeight (n k : ℕ) (v : Vertex (n+k)) : ℕ :=
  (Finset.univ.filter fun i : Fin (n+k) => n ≤ i.val ∧ v i = true).card

def ThreeStatement : Prop := (∀ n k, H 3 n k = threeValue n k) ∧
  ∀ n, 2 ≤ n → ∃ A, Works 3 n 3 A ∧ A.ncard = n+3 ∧ ∀ v ∈ A, 2 ≤ outerWeight n 3 v

def FourStatement : Prop :=
  (∀ n, 3 ≤ n → L n ≤ H 4 n 3 ∧ H 4 n 3 ≤ L n + 1 ∧
    (n%8 ∈ ([0,3,4,5,6,7] : List ℕ) → H 4 n 3 = L n)) ∧
  H 4 0 3 = 7 ∧ H 4 1 3 = 7 ∧ H 4 2 3 = 11

end Hypercube.PrescribedFace
