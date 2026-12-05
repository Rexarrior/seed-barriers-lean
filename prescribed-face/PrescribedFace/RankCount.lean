import PrescribedFace.Rank
namespace Hypercube.PrescribedFace.Rank
open Finset
open scoped Classical
noncomputable section

def D (r d : ℕ) := ∑ s : Finset (Fin d), (r-s.card)

private def emb (n k : ℕ) : Fin n ↪ Fin (n+k) := Fin.castLEEmb (by omega)

private def innerEquiv (n k : ℕ) :
    Finset (Fin n) ≃ {s : Finset (Fin (n+k)) // ¬outer n s} where
  toFun t := ⟨t.map (emb n k), by
    rintro ⟨i,hi,hle⟩
    obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    exact (Nat.not_le.mpr j.isLt) hle⟩
  invFun s := univ.filter (fun i => emb n k i ∈ s.val)
  left_inv t := by ext i; simp
  right_inv s := by
    apply Subtype.ext
    ext i
    constructor
    · intro hi
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
      exact (mem_filter.mp hj).2
    · intro hi
      have h : i.val < n := by
        by_contra! h
        exact s.property ⟨i,hi,h⟩
      exact mem_map.mpr ⟨⟨i.val,h⟩,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩

theorem dimension_split (r n k : ℕ) :
    (∑ s : {s : Finset (Fin (n+k)) // outer n s}, (r-s.val.card)) + D r n = D r (n+k) := by
  have he : D r n = ∑ s : {s : Finset (Fin (n+k)) // ¬outer n s}, (r-s.val.card) := by
    apply Fintype.sum_equiv (innerEquiv n k)
    intro s
    simp [innerEquiv]
  rw [he]
  exact Fintype.sum_subtype_add_sum_subtype (outer n) (fun s : Finset (Fin (n+k)) => r - s.card)

theorem rank_bound {A : Set (Vertex (n+k))} {B : Finset (Vertex (n+k))}
    (hr : 0 < r) (ha : Works r n k A) (sub : (B : Set _) ⊆ A)
    (link : ∀ v ∈ B, ∃ w ∈ face n k, (OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube.hypercube (n+k)).Adj v w) :
    D r (n+k) + B.card ≤ D r n + r*A.ncard := by
  have hs := dimension_split r n k
  have hb := dimension_bound hr ha link
  let f (v : A) := if v.val ∈ B then 1 else 0
  have hf : ∑ v : A, f v = B.card := by
    classical
    let e : {v : A // v.val ∈ B} ≃ B :=
      ⟨fun v => ⟨v.val.val,v.property⟩, fun b => ⟨⟨b.val,sub b.property⟩,b.property⟩,fun _ => rfl,fun _ => rfl⟩
    have hh := Fintype.card_congr e
    simpa [f,Finset.sum_boole, Fintype.card_subtype] using hh
  have hh : (∑ v : A, (r-f v)) + ∑ v : A, f v = r*A.ncard := by
    rw [← sum_add_distrib]
    have h (v : A) : r-f v + f v = r := by dsimp [f]; split <;> omega
    simp only [h,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Set.fintypeCard_eq_ncard,Nat.mul_comm]
  change _ ≤ ∑ v : A, (r-f v) at hb
  omega

theorem unrestricted_boundary (r n k : ℕ) (hr : 0 < r) : D r (n+k) ≤ D r n + r*H r n k := by
  obtain ⟨A,h,ha⟩ := H_attained r n k
  simpa [ha] using rank_bound (B := ∅) hr h (by simp) (by simp)

end
end Hypercube.PrescribedFace.Rank
