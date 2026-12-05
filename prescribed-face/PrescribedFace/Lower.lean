import PrescribedFace.RankCount
import PrescribedFace.Layers
namespace Hypercube.PrescribedFace
open Finset Rank
private theorem count (r d : ℕ) : D r d = ∑ m ∈ range r, d.choose m * (r-m) := by
  classical
  have hh := Finset.sum_powerset_apply_card (fun m => r-m) (x := (univ : Finset (Fin d)))
  simp only [powerset_univ,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at hh
  rw [D,hh]
  rcases le_total (d+1) r with h|h
  · apply Finset.sum_subset (range_mono h)
    intro m _ hm
    simp [Nat.choose_eq_zero_of_lt (by simp only [mem_range] at hm; omega : d < m)]
  · symm; apply Finset.sum_subset (range_mono h)
    intro m _ hm
    simp [Nat.sub_eq_zero_of_le (by simp only [mem_range] at hm; omega : r ≤ m)]

private theorem double_three (d : ℕ) : 2*D 3 d = d*d+3*d+6 := by
  have h : 2*d.choose 2 + d = d*d := by
    induction d with
    | zero => decide
    | succ d ih => rw [Nat.choose_succ_succ]; simp; nlinarith
  rw [count]
  simp [sum_range_succ]
  nlinarith

private theorem k_rank (k : ℕ) : 2*(k*(k+3)/2) = k*(k+3) := by
  have h : k*(k+3)%2 = 0 := by
    rw [Nat.mul_mod, Nat.add_mod]; have := Nat.mod_lt k (by decide : 0 < 2)
    interval_cases k % 2 <;> decide
  omega

theorem three_lower (n k : ℕ) :
    (k*n + k*(k+3)/2 + 2)/3 ≤ H 3 n k := by
  have h := unrestricted_boundary 3 n k (by decide)
  have he := double_three (n+k)
  have ho := double_three n
  have hh := k_rank k
  suffices k*n+k*(k+3)/2 ≤ 3*H 3 n k by omega
  nlinarith

theorem boundary_rank (r n k : ℕ) (hk : k < r) :
    D r (n+k) + k ≤ D r n + r*H r n k := by
  obtain ⟨A,h,ha⟩ := H_attained r n k
  obtain ⟨B,hc,hs,hl⟩ := mandatory_boundary h hk
  simpa [hc,ha] using rank_bound (by omega) h hs hl

theorem three_two_lower (n : ℕ) : (2*n+9)/3 ≤ H 3 n 2 := by
  have h := boundary_rank 3 n 2 (by decide)
  have he := double_three (n+2)
  have ho := double_three n
  suffices 2*n+7 ≤ 3*H 3 n 2 by omega
  nlinarith

private theorem four_count (n : ℕ) : D 4 n = 4+3*n+2*n.choose 2+n.choose 3 := by
  rw [count]
  simp [sum_range_succ]; ring

theorem four_lower (n : ℕ) : L n ≤ H 4 n 3 := by
  have h := boundary_rank 4 n 3 (by decide)
  simp only [four_count] at h
  have ch2 (j : ℕ) : (j+1).choose 2 = j.choose 2 + j := by rw [Nat.choose_succ_succ]; simp [add_comm]
  have ch3 (j : ℕ) : (j+1).choose 3 = j.choose 3 + j.choose 2 := by simpa only [Nat.add_comm] using Nat.choose_succ_succ j 2
  change _ ≤ _ at h
  rw [show n+3 = (n+1+1)+1 by omega] at h
  simp only [ch3,ch2] at h
  unfold L
  omega

theorem three_one_lower (n : ℕ) : 1 + (n+1)/2 ≤ H 3 n 1 := by
  classical
  obtain ⟨A,h,ha⟩ := H_attained 3 n 1
  let B := A.toFinset
  have sub : (B : Set _) ⊆ A := by simp [B]
  have link (v) (hv : v ∈ B) : ∃ w ∈ face n 1,
      (OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube.hypercube (n+1)).Adj v w := by
    let i := Fin.natAdd n (0 : Fin 1)
    have one : v i = true := by
      by_contra! hbit
      apply Set.disjoint_left.mp h.1 (sub hv)
      apply face_iff_layer.mpr
      funext j
      fin_cases j
      simpa [i, layer] using hbit
    have d : OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube.DiffOne v (flip v i) :=
      ⟨i,by simp [flip,one],fun j hj => by simp [flip,hj]⟩
    refine ⟨flip v i,face_iff_layer.mpr ?_,⟨fun e => d.choose_spec.1 (congrFun e _),Or.inl d⟩⟩
    funext j; fin_cases j; simp [layer,flip,i,one]
  have hb := rank_bound (by decide : 0 < 3) h sub link
  have c : B.card = A.ncard := (Set.ncard_eq_toFinset_card' _).symm
  rw [c,ha] at hb
  have e := double_three (n+1)
  have f := double_three n
  suffices n+2 ≤ 2*H 3 n 1 by omega
  nlinarith
end Hypercube.PrescribedFace
