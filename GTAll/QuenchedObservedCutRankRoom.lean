import GTAll.DeadlineUniformGrowth
import GTAll.AnnealedVanishingLocalizationCosts
namespace GTAll.Quenched
open Real Filter Topology

/-- One deterministic index pays all integer horizon restrictions at a
fixed positive terminal density. The ordinary population is then arbitrary
under its observed admissibility inequality. -/
theorem observed_cut_rank_room {d : ℕ → ℝ} {B c κ : ℝ} (Bp : 0<B) (_cp : 0<c) (kp : 0<κ) (ku : κ≤1)
    (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop,let T := B*n/(d n)^4
      0<(n:ℝ) ∧ 1≤d n ∧ d n/n<1 ∧ (d n)^7≤n ∧ (d n)^5≤n ∧ 8*B/c^2≤d n ∧
      1≤log n ∧ 2≤T ∧ 1≤T/(log n)^2 ∧ ⌊T⌋₊≤n ∧
      ∀ M₁ : ℕ,(M₁:ℝ)*(d n/n)≤1 → ⌊T⌋₊+M₁<⌈κ*n⌉₊ := by
  have dg := (component_window_rates pos lower upper).1
  have gp := deadline_uniform_growth (2/B) (div_pos two_pos Bp) pos lower upper
  filter_upwards [eventually_gt_atTop (0:ℕ),gp,GTAll.ERCenter.window_seventh_power pos upper,dg.eventually_ge_atTop (8*B/c^2),
    dg.eventually_gt_atTop (2*(B+1)/κ)] with n nn g deg dBig dRoom
  let T := B*n/(d n)^4
  have np : 0<(n:ℝ) := by exact_mod_cast nn
  obtain ⟨dt,_,ltwo,_,p1,_,horizon,_,_⟩ := g
  have d1 : 1≤d n := by linarith
  have dp := zero_lt_one.trans_le d1
  have l1 : 1≤log n := by linarith
  have lp := zero_lt_one.trans_le l1
  have tn : 0≤T := by dsimp only [T]; positivity
  have width : 2≤T/(log n)^2 := by
    calc 2 = B*(2/B) := by field_simp
         _ ≤ B*(n/((d n)^4*(log n)^2)) := mul_le_mul_of_nonneg_left horizon Bp.le
         _ = _ := by dsimp only [T]; ring
  have size : 2≤T := width.trans (div_le_self tn (one_le_pow₀ l1))
  have d4 : d n≤(d n)^4 := by simpa using pow_le_pow_right₀ d1 (by decide : 1≤4)
  have tiny : B*n/(d n)^4+(n:ℝ)/d n<κ*n := by
    calc _ ≤ B*n/d n+n/d n := add_le_add_right (div_le_div_of_nonneg_left (by positivity) dp d4) _
         _ = (B+1)/d n*n := by ring
         _ < κ*n := mul_lt_mul_of_pos_right ((div_lt_iff₀ dp).mpr (by linarith only [(div_lt_iff₀ kp).mp dRoom,Bp])) np
  have floor := Nat.floor_le tn
  have room : ⌊T⌋₊≤n := by
    have lt : T≤n := (le_add_of_nonneg_right (div_nonneg np.le dp.le)).trans (tiny.le.trans (mul_le_of_le_one_left np.le ku))
    exact_mod_cast floor.trans lt
  refine ⟨np,d1,p1,deg,(pow_le_pow_right₀ d1 (by decide : 5≤7)).trans deg,dBig,l1,size,by linarith only [width],room,?_⟩
  intro M₁ count
  have m1 : (M₁:ℝ)≤n/d n := (le_div_iff₀ dp).mpr (by
    have m := (div_le_iff₀ np).mp (show (M₁:ℝ)*d n/n≤1 by simpa only [mul_div_assoc] using count)
    simpa only [one_mul] using m)
  have cut := (add_le_add floor m1).trans_lt (tiny.trans_le (Nat.le_ceil (κ*n)))
  exact_mod_cast cut
end GTAll.Quenched
