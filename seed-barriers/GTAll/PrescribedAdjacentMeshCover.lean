import GTAll.PathMesh
namespace GTAll.Path
open Finset Set

/-- Every pair of nearby times on the closed interval lies in a common
double-width cell, including the final time and vanishing gaps. -/
theorem nearby_times_in_double_cell {R s t : ℝ} {N : ℕ} (Rp : 0<R) (Np : 0<N)
    (hs : s∈Icc 0 R) (_ht : t∈Icc 0 R) (ordered : s≤t) (near : t-s≤R/N) :
    ∃ i : Fin N, let δ := R/N
      s∈Icc (i.val*δ) (i.val*δ+2*δ) ∧ t∈Icc (i.val*δ) (i.val*δ+2*δ) := by
  let δ := R/N
  have np : 0<(N:ℝ) := by exact_mod_cast Np
  have dp : 0<δ := div_pos Rp np
  have endPoint : (N:ℝ)*δ=R := by dsimp only [δ]; field_simp
  have z : 0≤s/δ := div_nonneg hs.1 dp.le
  let i : Fin N := ⟨min ⌊s/δ⌋₊ (N-1),by have := min_le_right ⌊s/δ⌋₊ (N-1); omega⟩
  have low : (i.val:ℝ)*δ≤s := (le_div_iff₀ dp).mp ((show (i.val:ℝ)≤⌊s/δ⌋₊ by
    exact_mod_cast min_le_left ⌊s/δ⌋₊ (N-1)).trans (Nat.floor_le z))
  have hi : s≤(i.val:ℝ)*δ+δ := by
    by_cases inside : ⌊s/δ⌋₊≤N-1
    · have eq : i.val=⌊s/δ⌋₊ := min_eq_left inside
      have upper := (div_lt_iff₀ dp).mp (Nat.lt_floor_add_one (s/δ))
      rw [eq]; linarith only [upper]
    · have eq : i.val=N-1 := min_eq_right (by omega)
      have e : (i.val:ℝ)+1=N := by exact_mod_cast (show i.val+1=N by omega)
      exact hs.2.trans_eq (by rw [←endPoint,←e]; ring)
  change t-s≤δ at near
  exact ⟨i,⟨low,by linarith only [hi,dp]⟩,⟨low.trans ordered,by linarith only [hi,near]⟩⟩
end GTAll.Path
