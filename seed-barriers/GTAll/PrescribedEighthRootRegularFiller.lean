import GTAll.PrescribedEvenRegularCompletion
import GTAll.PrescribedEvenPopulationRounding
namespace GTAll.Prescribed
open Filter Topology Real

/-- On sufficiently large rows, every prescribed degree is the same
even integer just below n^(1/8). Small rows are completed by an empty graph. -/
noncomputable def eighthDegree (n : ℕ) : ℕ := 2*⌊(1/2:ℝ)*(n:ℝ)^((8:ℝ)⁻¹)⌋₊
noncomputable def eighthRegularList (n : ℕ) (_ : Fin n) : ℕ :=
  if eighthDegree n<n then eighthDegree n else 0

theorem eighth_regular_graphical (n : ℕ) : listGraphical (eighthRegularList n) := by
  by_cases h : eighthDegree n<n
  · change listGraphical (fun i => eighthRegularList n i)
    simpa only [eighthRegularList,if_pos h] using even_regular_list_graphical (n:=n) (m:=⌊(1/2:ℝ)*(n:ℝ)^((8:ℝ)⁻¹)⌋₊) h
  · refine ⟨⊥,fun i => ?_⟩
    simp [eighthRegularList,h,SimpleGraph.neighborSet]

theorem eighth_regular_scales :
    let d (n : ℕ) : ℝ := eighthDegree n
    Tendsto d atTop atTop ∧ (∀ᶠ n in atTop,0<eighthDegree n ∧ eighthDegree n<n) ∧
    Tendsto (fun n : ℕ => d n^4/n) atTop (𝓝 0) ∧ Tendsto (fun n : ℕ => (n:ℝ)/d n^5) atTop atTop := by
  intro d
  let x (n : ℕ) := (n:ℝ)^((8:ℝ)⁻¹)
  have xg : Tendsto x atTop atTop := (tendsto_rpow_atTop (by norm_num : 0<(8:ℝ)⁻¹)).comp tendsto_natCast_atTop_atTop
  have xpow (n : ℕ) : x n^8=n := rpow_inv_natCast_pow (Nat.cast_nonneg n) (by decide : 8≠0)
  have ratio : Tendsto (fun n => d n/x n) atTop (𝓝 1) := even_degree_rounding_limit xg zero_le_one
  have dg := (ratio.pos_mul_atTop zero_lt_one xg).congr' ((xg.eventually_gt_atTop 0).mono
    (fun n h => div_mul_cancel₀ (d n) h.ne'))
  have cap (n : ℕ) : d n≤x n := by
    have xp : 0≤x n := rpow_nonneg (Nat.cast_nonneg n) _
    have floor := Nat.floor_le (mul_nonneg (by norm_num : (0:ℝ)≤1/2) xp)
    change ((2*⌊(1/2:ℝ)*x n⌋₊:ℕ):ℝ)≤_
    push_cast; linarith
  have rows : ∀ᶠ n in atTop,0<d n ∧ 1<x n ∧ d n≤x n := by
    filter_upwards [dg.eventually_gt_atTop 0,xg.eventually_gt_atTop 1] with n dp xp
    exact ⟨dp,xp,cap n⟩
  refine ⟨dg,?_,?_,?_⟩
  · filter_upwards [rows] with n h
    have less : x n<(n:ℝ) := by
      rw [←xpow]
      simpa only [pow_one] using pow_lt_pow_right₀ h.2.1 (show 1<8 by decide)
    have a : 0<(eighthDegree n:ℝ) := h.1
    have b : (eighthDegree n:ℝ)<n := h.2.2.trans_lt less
    exact ⟨by exact_mod_cast a,by exact_mod_cast b⟩
  · have inv := (tendsto_inv_atTop_zero (𝕜:=ℝ)).comp ((tendsto_pow_atTop (by decide : 4≠0)).comp xg)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds inv
    · exact .of_forall (fun n => div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _))
    · filter_upwards [rows] with n h
      have xp := zero_lt_one.trans h.2.1
      calc d n^4/n ≤ x n^4/n := div_le_div_of_nonneg_right (pow_le_pow_left₀ h.1.le h.2.2 _) (Nat.cast_nonneg _)
           _ = (x n^4)⁻¹ := by rw [←xpow]; field_simp [xp.ne']; ring
  · apply tendsto_atTop_mono' atTop _ ((tendsto_pow_atTop (by decide : 3≠0)).comp xg)
    filter_upwards [rows] with n h
    apply (le_div_iff₀ (pow_pos h.1 5)).mpr
    rw [←xpow]
    have xp := zero_lt_one.trans h.2.1
    calc x n^3*d n^5 ≤ x n^3*x n^5 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.1.le h.2.2 5) (pow_nonneg xp.le _)
         _ = x n^8 := by ring
end GTAll.Prescribed
