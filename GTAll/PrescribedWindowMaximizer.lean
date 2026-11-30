import GTAll.PrescribedTheorem
import GTAll.ERThresholdLaw

namespace GTAll.Prescribed
open Filter Topology Real Set MeasureTheory GTAll.Rows GTAll.ERCenter

/-- Uniform constants for the physically specified list and the actual iid
threshold law, applying to every accessible maximizer (including very small
positive deficit). This pins the rank used by the clock variance. -/
theorem true_prescribed_maximizer (c C q β : ℝ) (qp : 0<q) (βp : 0<β) (βq : β<q) (β1 : β<1) :
    ∃ k₀ D E : ℝ,0<k₀ ∧ 0<D ∧ 0<E ∧
    ∀ᶠ d : ℝ in atTop,∀ n : ℕ,0<n → ∀ j : Fin n → ℕ,
    (∀ i,0<j i) → mean (fun i => (j i:ℝ))=d → (∀ i,|(j i:ℝ)-d|≤C*sqrt d) →
    ∀ ν : Measure ℕ,[IsProbabilityMeasure ν] →
    ν.real {0}=0 → ν.real {1}=(1-c/d)/d → q≤ν.real {2} →
    let g := thresholdCDF ν
    let F := response j d g
    let B := b j d g
    let A := K j d g
    k₀*d^2≤A ∧ A≤4*d^2 ∧ |B|≤D/d ∧
    (∃ z∈Icc 0 β,∀ y∈Icc 0 β,GTAll.barrier F y≤GTAll.barrier F z) ∧
    (∀ z∈Icc 0 β,(∀ y∈Icc 0 β,GTAll.barrier F y≤GTAll.barrier F z) → 0<B →
      |z/(B/A)-1|≤E*(B/d) ∧ |GTAll.barrier F z/(B^2/(2*A))-1|≤E*(B/d)) := by
  obtain ⟨eps,margin,k₀,D,E,_,_,kp,Dp,Ep,proof⟩ := prescribed_barrier c C q β qp βp βq β1
  refine ⟨k₀,D,E,kp,Dp,Ep,?_⟩
  filter_upwards [proof] with d p
  intro n np j jp avg env ν _ zero one two g F B A
  letI : Nonempty (Fin n) := ⟨⟨0,np⟩⟩
  have h := (GTAll.ERCenter.threshold_law_of_atoms ν zero one two).1
  have data : ListData c C q d j g :=
    ⟨jp,avg,env,h.zero,h.support,(fun _ _ y => measureReal_mono (Iic_subset_Iic.mpr y)),h.first,h.second⟩
  obtain ⟨Alo,Ahi,Bhi,_,_,_,s,spec,rate⟩ := p j g data
  refine ⟨Alo,Ahi,Bhi,⟨s,spec.mem,?_⟩,?_⟩
  · intro y ymem
    by_cases same : y=s
    · rw [same]
    · exact (spec.max y ymem same).le
  · intro z zmem mx bp
    have eq : z=s := by
      by_cases same : z=s
      · exact same
      · exact False.elim ((not_lt_of_ge (mx s spec.mem)) (spec.max z zmem same))
    subst z
    exact rate bp

/-- From the printed coefficient bounds, the exposure at any positive-deficit
maximizer is asymptotic to b/K and d times that exposure vanishes. -/
theorem gaussian_rank_scale_limits {d b K z : ℕ → ℝ} {c₀ C E : ℝ} (c₀p : 0<c₀) (Cp : 0<C) (Ep : 0<E)
    (dg : Tendsto d atTop atTop)
    (data : ∀ᶠ n in atTop,0<b n ∧ c₀*(d n)^2≤K n ∧ b n≤C/d n ∧
      |z n/(b n/K n)-1|≤E*(b n/d n)) :
    Tendsto (fun n => z n/(b n/K n)) atTop (𝓝 1) ∧ Tendsto (fun n => d n*z n) atTop (𝓝 0) := by
  have inv := (tendsto_inv_atTop_zero (𝕜:=ℝ)).comp dg
  have sq := inv.pow 2
  rw [zero_pow (by decide : 2≠0)] at sq
  have small := sq.const_mul (E*C)
  rw [mul_zero] at small
  have bounds := data.and (dg.eventually_gt_atTop 0)
  have ratio : Tendsto (fun n => z n/(b n/K n)) atTop (𝓝 1) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simp only [Real.dist_eq]
    apply squeeze_zero' (.of_forall fun _ => abs_nonneg _) _ small
    filter_upwards [bounds] with n h
    obtain ⟨⟨_,_,hi,err⟩,dp⟩ := h
    exact err.trans ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hi dp.le) Ep.le).trans_eq (by dsimp only [Function.comp_apply]; ring))
  have cap := sq.const_mul (C/c₀)
  rw [mul_zero] at cap
  have bd : Tendsto (fun n => d n*(b n/K n)) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ cap
    · filter_upwards [bounds] with n h; exact mul_nonneg h.2.le (div_nonneg h.1.1.le ((mul_pos c₀p (sq_pos_of_pos h.2)).trans_le h.1.2.1).le)
    · filter_upwards [bounds] with n h
      have v := div_le_div₀ (div_nonneg Cp.le h.2.le) h.1.2.2.1 (mul_pos c₀p (sq_pos_of_pos h.2)) h.1.2.1
      exact (mul_le_mul_of_nonneg_left v h.2.le).trans_eq (by dsimp only [Function.comp_apply]; field_simp [h.2.ne',c₀p.ne']; ring)
  refine ⟨ratio,?_⟩
  have m := bd.mul ratio
  rw [zero_mul] at m
  apply m.congr'
  filter_upwards [bounds] with n h
  have kp := (mul_pos c₀p (sq_pos_of_pos h.2)).trans_le h.1.2.1
  field_simp [h.1.1.ne',kp.ne']; ring

end GTAll.Prescribed
