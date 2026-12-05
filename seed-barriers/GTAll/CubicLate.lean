import GTAll.BlockHits

namespace GTAll.CubicPassage
open GTAll.Prescribed GTAll.Rows Set Filter
set_option autoImplicit false

theorem choose_late_scale {q β ε : ℝ} (qp : 0<q) (bq : β<q) (ep : 0<ε) :
    ∃ U : ℝ, ε≤U ∧ (q+β)/2≤q*(U/(12+U))^3 := by
  let U := ε+72*q/(q-β)
  have gap := sub_pos.mpr bq
  have eu : ε≤U := by dsimp [U]; linarith [div_pos (by positivity : 0<72*q) gap]
  have up := ep.trans_le eu
  let x := U/(12+U)
  have xp : 0≤x := by dsimp [x]; positivity
  have cub : 1-3*(1-x)≤x^3 := by nlinarith only [mul_nonneg (sq_nonneg (1-x)) (by linarith only [xp] : 0≤x+2)]
  have v : 72*q≤(12+U)*(q-β) := by
    have e : U*(q-β)=ε*(q-β)+72*q := by dsimp [U]; field_simp
    nlinarith only [e,gap,mul_nonneg ep.le gap.le]
  have tr : 3*q*(1-x)≤(q-β)/2 := by
    have eq : 3*q*(1-x)=36*q/(12+U) := by dsimp [x]; field_simp; ring
    rw [eq,div_le_iff₀ (by linarith : 0<12+U)]
    linear_combination v/2
  exact ⟨U,eu,by nlinarith only [tr,mul_le_mul_of_nonneg_left cub qp.le]⟩

theorem prescribed_late {q β ε : ℝ} (qp : 0<q) (b1 : β≤1) (bq : β<q) (ep : 0<ε) :
    ∃ m : ℝ,0<m ∧ ∀ᶠ d : ℝ in atTop,∀ {V : Type} [Fintype V] [Nonempty V] (deg : V → ℕ)
      (g : ℕ → ℝ), mean (fun i => (deg i:ℝ))=d → (∀ i,d/2≤deg i) → g 0=0 → (∀ i,g i∈Icc 0 1) → Monotone g →
      (∀ i,3 ≤ i → q≤g i) → ∀ z∈Icc (ε/d) β,m≤GTAll.Prescribed.response deg d g z-z := by
  obtain ⟨U,eu,large⟩ := choose_late_scale qp bq ep
  let a := q*(ε/(12+ε))^3
  have ap : 0<a := by dsimp [a]; positivity
  refine ⟨min (a/2) ((q-β)/2),lt_min (by positivity) (half_pos (sub_pos.mpr bq)),?_⟩
  filter_upwards [eventually_ge_atTop (24:ℝ),eventually_ge_atTop U,eventually_ge_atTop (2*U/a)] with d d24 dU dA
  intro V _ _ deg g avg lower zero hg mg mass z hz
  have dp : 0<d := by linarith
  have dz (i : V) : 0<deg i := by exact_mod_cast (show (0:ℝ)<deg i by linarith [lower i])
  have mono := (probability_properties dp avg dz zero hg mg).2.1
  have zz : z∈Icc 0 1 := ⟨(div_nonneg ep.le dp.le).trans hz.1,hz.2.trans b1⟩
  by_cases early : z≤U/d
  · have l := prescribed_three_hit deg d24 avg lower qp.le ep.le (eu.trans dU) g (fun j => (hg j).1) mass
    have v := mono (show ε/d∈Icc 0 1 from ⟨div_nonneg ep.le dp.le,(div_le_one dp).mpr (eu.trans dU)⟩) zz hz.1
    have small : U/d≤a/2 := (div_le_iff₀ dp).mpr (by linear_combination ((div_le_iff₀ ap).mp dA)/2)
    apply (min_le_left _ _).trans
    change a≤_ at l; linarith
  · have up := ep.trans_le eu
    have u := prescribed_three_hit deg d24 avg lower qp.le up.le dU g (fun j => (hg j).1) mass
    have v := mono (show U/d∈Icc 0 1 from ⟨div_nonneg up.le dp.le,(div_le_one dp).mpr dU⟩) zz (le_of_lt (lt_of_not_ge early))
    apply (min_le_right _ _).trans
    linarith only [large,u,v,hz.2]

end GTAll.CubicPassage
