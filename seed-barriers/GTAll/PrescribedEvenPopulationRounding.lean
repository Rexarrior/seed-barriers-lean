import GTAll.PrescribedBrownianUnits
namespace GTAll.Prescribed
open Filter Topology Real

/-- Rounding each degree down to an even integer preserves its asymptotic
scale, including a zero multiplier. -/
theorem even_degree_rounding_limit {x : ℕ → ℝ} (grow : Tendsto x atTop atTop) {s : ℝ} (hs : 0≤s) :
    Tendsto (fun n => ((2*⌊(s/2)*x n⌋₊:ℕ):ℝ)/x n) atTop (𝓝 s) := by
  have lim := (tendsto_nat_floor_mul_div_atTop (div_nonneg hs (by norm_num : (0:ℝ)≤2))).comp grow
  convert lim.const_mul 2 using 1
  · ext n; dsimp only [Function.comp_apply]; push_cast; ring
  · ring

/-- Split all n labels into classes of sizes floor(n/2) and n-floor(n/2).
Both exact fractions converge to one half. -/
theorem halves_of_population :
    Tendsto (fun n : ℕ => ((n/2:ℕ):ℝ)/n) atTop (𝓝 (1/2:ℝ)) ∧
    Tendsto (fun n : ℕ => ((n-n/2:ℕ):ℝ)/n) atTop (𝓝 (1/2:ℝ)) := by
  have vanish : Tendsto (fun n : ℕ => (1:ℝ)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have left : Tendsto (fun n : ℕ => ((n/2:ℕ):ℝ)/n) atTop (𝓝 (1/2:ℝ)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun n : ℕ => 1/2-(1:ℝ)/n) (h:=fun _ => (1:ℝ)/2)
    · simpa only [sub_zero] using (tendsto_const_nhds (x:=(1:ℝ)/2)).sub vanish
    · exact tendsto_const_nhds
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      have hp : 0<(n:ℝ) := by exact_mod_cast hn
      have bound : (n:ℝ)≤2*(n/2:ℕ)+1 := by exact_mod_cast (by omega : n≤2*(n/2)+1)
      apply (le_div_iff₀ hp).mpr
      calc ((1:ℝ)/2-1/n)*n=(n:ℝ)/2-1 := by field_simp [hp.ne']; ring
           _≤((n/2:ℕ):ℝ) := by linarith only [bound]
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      have hp : 0<(n:ℝ) := by exact_mod_cast hn
      have bound : 2*((n/2:ℕ):ℝ)≤n := by exact_mod_cast (by omega : 2*(n/2)≤n)
      exact (div_le_iff₀ hp).mpr (by linarith)
  refine ⟨left,?_⟩
  have right := (tendsto_const_nhds (x:=(1:ℝ))).sub left
  norm_num at right
  refine right.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [Nat.cast_sub (Nat.div_le_self n 2)]
  field_simp [(Nat.cast_ne_zero.mpr hn.ne' : (n:ℝ)≠0)]
end GTAll.Prescribed
