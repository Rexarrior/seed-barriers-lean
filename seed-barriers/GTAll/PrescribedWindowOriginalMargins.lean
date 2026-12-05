import GTAll.PrescribedWindowMaximizer
import GTAll.ClockTileTimes

namespace GTAll.Prescribed
open Filter Set Real MeasureTheory GTAll.ERCenter GTAll.Clocks GTAll.ClockMargins

/-- Both deterministic margins in eq:pw-margins. The constants precede the
degree, length, list, threshold law, budget, and physical time. The result
allows either sign of b and any nonnegative real seed budget. -/
theorem original_intermediate_margins (c C q β : ℝ) (qp : 0<q) (βp : 0<β) (βq : β<q) (β1 : β<1) :
    ∃ ε c₁ : ℝ,0<ε ∧ 0<c₁ ∧ ∀ᶠ d : ℝ in atTop,∀ n : ℕ,0<n → ∀ j : Fin n → ℕ,
    (∀ i,0<j i) → mean (fun i => (j i:ℝ))=d → (∀ i,|(j i:ℝ)-d|≤C*sqrt d) →
    ∀ ν : Measure ℕ,[IsProbabilityMeasure ν] → ν.real {0}=0 → ν.real {1}=(1-c/d)/d → q≤ν.real {2} →
    let g := thresholdCDF ν
    let F := response j d g
    let B := b j d g
    let A := K j d g
    ∀ a : ℝ,0≤a →
    let D u := (n:ℝ)*d*(1-hitProb u)*GTAll.drift F (a/n) (hitProb u)
    (∀ u,0≤u → 8*max B 0/A≤hitProb u → hitProb u≤ε/d → c₁*n*d*A*u^2≤D u) ∧
    (∀ u∈Icc (clockTime (ε/d)) (clockTime β),c₁*n*d≤D u) := by
  obtain ⟨ε,m,k,_,_,εp,mp,kp,_,_,base⟩ := prescribed_barrier c C q β qp βp βq β1
  let W := 1-β
  have wp : 0<W := sub_pos.mpr β1
  let c₁ := min (W^3/8) (W*m)
  have cp : 0<c₁ := lt_min (div_pos (pow_pos wp 3) (by norm_num)) (mul_pos wp mp)
  refine ⟨ε,c₁,εp,cp,?_⟩
  filter_upwards [base,eventually_gt_atTop (0:ℝ),eventually_ge_atTop (ε/β)] with d h dp size
  intro n np j jp avg env ν _ zero one two g F B A a an D
  letI : Nonempty (Fin n) := ⟨⟨0,np⟩⟩
  have nr : 0<(n:ℝ) := by exact_mod_cast np
  have law := (threshold_law_of_atoms ν zero one two).1
  have data : ListData c C q d j g := ⟨jp,avg,env,law.zero,law.support,
    (fun _ _ xy => measureReal_mono (Iic_subset_Iic.mpr xy)),law.first,law.second⟩
  obtain ⟨al,_,_,_,late,early,_⟩ := h j g data
  have Ap : 0<A := (mul_pos kp (sq_pos_of_pos dp)).trans_le al
  have prop := probability_properties dp avg jp data.zero data.bounded data.monotone
  have cut : ε/d≤β := (div_le_iff₀ dp).mpr (by linarith only [(div_le_iff₀ βp).mp size])
  have monot : Monotone hitProb := fun x y xy => sub_le_sub_left (exp_le_exp.mpr (neg_le_neg xy)) 1
  have baseheight {z : ℝ} (zn : 0≤z) (zb : z≤β) : F z-z≤GTAll.drift F (a/n) z := by
    have add := mul_nonneg (div_nonneg an nr.le) (sub_nonneg.mpr ((prop.2.2 z ⟨zn,zb.trans_lt β1⟩).le))
    unfold GTAll.drift
    nlinarith only [add]
  have outer (z : ℝ) (zb : z≤β) : W≤1-z := sub_le_sub_left zb 1
  have nd := mul_pos nr dp
  constructor
  · intro u un lo hi
    let z := hitProb u
    have inv := clock_time_hit un
    have zn : 0≤z := inv.1.1
    have zb : z≤β := hi.trans cut
    have zprice := (clock_inverse zn zb β1).2.2
    rw [inv.2] at zprice
    have du : W*u≤z := by linarith only [(le_div_iff₀ wp).mp zprice]
    have hquad : A*z^2/8≤GTAll.drift F (a/n) z := (early z ⟨zn,hi⟩ lo).trans (baseheight zn zb)
    have sq := pow_le_pow_left₀ (mul_nonneg wp.le un) du 2
    have price := mul_le_mul (outer z zb) hquad (by positivity) ((outer z zb).trans' wp.le)
    have det : c₁*A*u^2≤W*(A*z^2/8) := by
      have price₁ := mul_le_mul_of_nonneg_right (min_le_left (W^3/8) (W*m)) (mul_nonneg Ap.le (sq_nonneg u))
      have price₂ := mul_le_mul_of_nonneg_left sq (mul_nonneg wp.le Ap.le)
      change min (W^3/8) (W*m)*A*u^2≤_
      calc min (W^3/8) (W*m)*A*u^2 = min (W^3/8) (W*m)*(A*u^2) := by ring
           _ ≤ W^3/8*(A*u^2) := price₁
           _ = (W*A*(W*u)^2)/8 := by ring
           _ ≤ (W*A*z^2)/8 := div_le_div_of_nonneg_right price₂ (by norm_num)
           _ = _ := by ring
    dsimp only [D]
    linarith only [mul_le_mul_of_nonneg_left (det.trans price) nd.le]
  · intro u bounds
    have q₁ := (clock_inverse (div_nonneg εp.le dp.le) cut β1).2.1
    have q₂ := (clock_inverse βp.le le_rfl β1).2.1
    have lo : ε/d≤hitProb u := q₁.symm.trans_le (monot bounds.1)
    have hi := (monot bounds.2).trans_eq q₂
    have zn := (div_nonneg εp.le dp.le).trans lo
    have margin := (late (hitProb u) ⟨lo,hi⟩).trans (baseheight zn hi)
    have price := mul_le_mul (outer _ hi) margin mp.le ((outer _ hi).trans' wp.le)
    have bound := (min_le_right (W^3/8) (W*m)).trans price
    dsimp only [D]
    change min (W^3/8) (W*m)*n*d≤_
    linarith only [mul_le_mul_of_nonneg_left bound nd.le]

end GTAll.Prescribed
