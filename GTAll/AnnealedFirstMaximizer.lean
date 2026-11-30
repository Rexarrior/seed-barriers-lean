import GTAll.ERCenterTheorem
import GTAll.ConvergeWindowRates

namespace GTAll.ERCenter
open Classical Filter Topology Finset Real

theorem exists_grid_maximizer (B : ℕ → ℝ) (M : ℕ) : ∃ t,Maximizes B M t := by
  obtain ⟨t,ht,h⟩ := (range (M+1)).exists_max_image B ⟨0,mem_range.mpr (Nat.zero_lt_succ _)⟩
  exact ⟨t,Nat.le_of_lt_succ (mem_range.mp ht),fun j hj => h j (mem_range.mpr (Nat.lt_succ_of_le hj))⟩

noncomputable def firstGridMax (B : ℕ → ℝ) (M : ℕ) : ℕ := Nat.find (exists_grid_maximizer B M)

theorem first_grid_max_of_center {c q L d : ℝ} {n k : ℕ} {g : ℕ → ℝ} {z U V : ℝ}
    (h : SeedCenter c q L d n g k z U V) :
    firstGridMax (height n (d/n) g) (cutoff L n d)=k := by
  let B := height n (d/n) g
  let M := cutoff L n d
  let j := firstGridMax B M
  have hj : Maximizes B M j := Nat.find_spec (exists_grid_maximizer B M)
  have hk : Maximizes B M k := (h.times k).mpr (Or.inl rfl)
  have le : j≤k := Nat.find_min' (exists_grid_maximizer B M) hk
  rcases (h.times j).mp hj with e | ⟨_,e⟩
  · exact e
  · omega

theorem window_fifth_power {d : ℕ → ℝ} (growth : Tendsto d atTop atTop)
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop,(d n)^5≤n := by
  filter_upwards [growth.eventually_ge_atTop 1,upper.eventually (gt_mem_nhds zero_lt_one),
    eventually_gt_atTop (0:ℕ)] with n d1 ratio nz
  have np : 0<(n:ℝ) := by exact_mod_cast nz
  have le := ((div_lt_one (Real.rpow_pos_of_pos np _)).mp ratio).le
  exact (pow_le_pow_right₀ d1 (by decide : 5≤7)).trans ((pow_le_pow_left₀ (zero_le_one.trans d1) le 7).trans_eq
    (Real.rpow_inv_natCast_pow np.le (by decide : 7≠0)))

end GTAll.ERCenter
