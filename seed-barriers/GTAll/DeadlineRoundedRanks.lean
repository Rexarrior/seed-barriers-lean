import GTAll.DeadlineInverseSums
import GTAll.DeadlineAdmissionTransfer

namespace GTAll.Service
open Finset GTAll.Quenched

/-- Exact integer ranks surrounding the preminimum clock. Both blocks have
at least Δ/2 ranks and every rank used is at distance at least Δ from F. -/
theorem rounded_deadline_rank_geometry {F J Δ : ℝ} (large : 2≤Δ) (Jp : 3≤J)
    (room : 0≤F-(J+1)*Δ) :
    let l := ⌊F-(J+1)*Δ⌋₊
    let b := ⌊F-J*Δ⌋₊
    let u := ⌈F-(J-1)*Δ⌉₊
    l<b ∧ b<u ∧ Δ≤F-(u:ℝ) ∧ F-(l:ℝ)≤(J+2)*Δ ∧
      Δ/2≤((b-l:ℕ):ℝ) ∧ Δ/2≤((u-b:ℕ):ℝ) := by
  let l := ⌊F-(J+1)*Δ⌋₊
  let b := ⌊F-J*Δ⌋₊
  let u := ⌈F-(J-1)*Δ⌉₊
  have lf : (l:ℝ)≤F-(J+1)*Δ := Nat.floor_le room
  have lf' : F-(J+1)*Δ<(l:ℝ)+1 := Nat.lt_floor_add_one _
  have bp : 0≤F-J*Δ := by linarith
  have bf : (b:ℝ)≤F-J*Δ := Nat.floor_le bp
  have bf' : F-J*Δ<(b:ℝ)+1 := Nat.lt_floor_add_one _
  have up : 0≤F-(J-1)*Δ := by linarith
  have uc : F-(J-1)*Δ≤(u:ℝ) := Nat.le_ceil _
  have uc' : (u:ℝ)<F-(J-1)*Δ+1 := Nat.ceil_lt_add_one up
  have lb : l<b := by exact_mod_cast (show (l:ℝ)<b by linarith)
  have bu : b<u := by exact_mod_cast (show (b:ℝ)<u by linarith)
  dsimp only
  change l<b ∧ b<u ∧ _ ∧ _ ∧ Δ/2≤((b-l:ℕ):ℝ) ∧ Δ/2≤((u-b:ℕ):ℝ)
  rw [Nat.cast_sub lb.le,Nat.cast_sub bu.le]
  exact ⟨lb,bu,by nlinarith [mul_nonneg (sub_nonneg.mpr Jp) (by linarith : 0≤Δ)],by linarith,by linarith,by linarith⟩

/-- The finite prefix convention in the physical calendar coincides exactly
with the integer sum over the range used to define τ. -/
theorem deadline_prefix_eq_range (u j : ℕ) (le : j≤u) (f : ℕ → ℝ) :
    prefixSum u j f=∑ i∈range j,f i := by
  unfold prefixSum
  apply sum_bij (fun (i : Fin u) _ => i.val)
  · intro i hi; exact mem_range.mpr (mem_filter.mp hi).2
  · intro i _ k _ eq; exact Fin.ext eq
  · intro i hi
    have ij := mem_range.mp hi
    exact ⟨⟨i,ij.trans_le le⟩,mem_filter.mpr ⟨mem_univ _,ij⟩,rfl⟩
  · intros; rfl

end GTAll.Service
