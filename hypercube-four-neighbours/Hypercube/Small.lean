import Hypercube.Dynamics

open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube
namespace Hypercube

def flip {d : ℕ} (x : Fin d → Bool) (i : Fin d) : Fin d → Bool :=
  Function.update x i (!x i)

theorem eq_flip {d : ℕ} {x y : Fin d → Bool} (h : DiffOne x y) :
    ∃ i, y = flip x i := by
  obtain ⟨i,hi,ho⟩ := h
  refine ⟨i,funext fun j => ?_⟩
  by_cases e : j = i
  · subst j
    simpa [flip] using (show y i = !x i by cases hx : x i <;> cases hy : y i <;> simp_all)
  · simp [flip,Function.update_of_ne e, (ho j e).symm]

theorem neighbor_flip {d : ℕ} {x y : Fin d → Bool} (hadj : (hypercube d).Adj x y) :
    ∃ i, y = flip x i := by
  rcases hadj.2 with h | ⟨i,h,he⟩
  · exact eq_flip h
  · exact eq_flip ⟨i,Ne.symm h,fun j hj => (he j hj).symm⟩

theorem flip_bits (d x : ℕ) (i : Fin d) : flip (bits d x) i = bits d (x ^^^ 2^i.val) := by
  funext j
  by_cases e : j = i
  · subst j; simp [flip,bits,Nat.testBit_xor]
  · have hn : i.val ≠ j.val := fun h => e (Fin.ext h.symm)
    simp [flip,bits,e, Nat.testBit_xor,Nat.testBit_two_pow,hn]

theorem cube_neighbor_bound {d : ℕ} (v : Fin d → Bool) :
    ((hypercube d).neighborSet v).ncard ≤ d := by
  classical
  have hs : (hypercube d).neighborSet v ⊆ Set.range (flip v) := by
    intro w hw
    rcases hw.2 with h | h
    · obtain ⟨i,e⟩ := eq_flip h
      exact ⟨i,e.symm⟩
    · obtain ⟨i,hi,hm⟩ := h
      obtain ⟨j,e⟩ := eq_flip (show DiffOne v w from ⟨i,Ne.symm hi,fun k h => (hm k h).symm⟩)
      exact ⟨j,e.symm⟩
  calc
    _ ≤ (Set.range (flip v)).ncard := Set.ncard_le_ncard hs
    _ ≤ Fintype.card (Fin d) := by
      rw [← Set.image_univ]
      simpa using (Set.ncard_image_le (s := Set.univ) (f := flip v))
    _ = _ := Fintype.card_fin d

theorem small_exact (d : ℕ) (hd : d < 4) : m (hypercube d) 4 = 2^d := by
  have halt (A : Set (Fin d → Bool)) (n : ℕ) : infectIter (hypercube d) 4 A n = A := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change infectStep _ _ (infectIter _ _ _ n) = _
      rw [ih]
      ext v
      refine ⟨?_, fun hv => Or.inl hv⟩
      rintro (ha | ha)
      · exact ha
      · have hb := Set.ncard_le_ncard (Set.inter_subset_left : (hypercube d).neighborSet v ∩ A ⊆ _)
        have hc := cube_neighbor_bound v
        change 4 ≤ _ at ha
        omega
  apply Nat.le_antisymm
  · simpa using minimum_le (G := hypercube d) (r := 4) (A := Set.univ) (fun v => ⟨0,Set.mem_univ v⟩)
  · apply minimum_lower
    intro A h
    have H : A = Set.univ := Set.eq_univ_of_forall (fun v => by
      obtain ⟨n,hn⟩ := h v
      rwa [halt] at hn)
    simp [H]

end Hypercube
