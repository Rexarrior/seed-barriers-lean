import GTAll.PrescribedRoundedClassScales
namespace GTAll.Prescribed
open Filter Topology Real

/-- Replace the nominal center S by the actual empirical mean d of unequal
classes. This pays for half-population rounding in the square-root scale,
the variance normalization and the degree envelope. -/
theorem empirical_class_scales (S D d t : ℕ → ℝ) (s z : ℝ)
    (sg : Tendsto S atTop atTop) (target : Tendsto (fun n => S n/t n) atTop (𝓝 s))
    (dev : Tendsto (fun n => D n/sqrt (S n)) atTop (𝓝 z))
    (narrow : Tendsto (fun n => D n/S n) atTop (𝓝 0))
    (actual : ∀ᶠ n in atTop,|d n-S n|≤D n) :
    Tendsto d atTop atTop ∧ Tendsto (fun n => d n/t n) atTop (𝓝 s) ∧
    Tendsto (fun n => D n/sqrt (d n)) atTop (𝓝 z) ∧
    ∀ᶠ n in atTop,2*D n≤(2*(z+1))*sqrt (d n) := by
  have ratio : Tendsto (fun n => d n/S n) atTop (𝓝 1) := by
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    filter_upwards [actual,sg.eventually_gt_atTop 0,narrow.eventually (gt_mem_nhds ep)] with n bound pos small
    rw [Real.dist_eq,show d n/S n-1=(d n-S n)/S n by field_simp,abs_div,abs_of_pos pos]
    exact (div_le_div_of_nonneg_right bound pos.le).trans_lt small
  have dg : Tendsto d atTop atTop := (ratio.pos_mul_atTop zero_lt_one sg).congr' <|
    (sg.eventually_gt_atTop 0).mono (fun n pos => div_mul_cancel₀ _ pos.ne')
  have scale1 := ratio.mul target
  rw [one_mul] at scale1
  have scale : Tendsto (fun n => d n/t n) atTop (𝓝 s) :=
    scale1.congr' ((sg.eventually_gt_atTop 0).mono fun n hn => by change d n/S n*(S n/t n)=d n/t n; field_simp [hn.ne'])
  have rel := Real.continuous_sqrt.continuousAt.tendsto.comp ratio
  rw [sqrt_one] at rel
  have rootRatio : Tendsto (fun n => sqrt (d n)/sqrt (S n)) atTop (𝓝 1) := rel.congr' <|
    (dg.eventually_gt_atTop 0).mono fun n p => sqrt_div p.le _
  have width := dev.div rootRatio one_ne_zero
  rw [div_one] at width
  have spread : Tendsto (fun n => D n/sqrt (d n)) atTop (𝓝 z) := by
    refine width.congr' ((sg.eventually_gt_atTop 0).mono fun n pos => ?_)
    change (D n/sqrt (S n))/(sqrt (d n)/sqrt (S n))=D n/sqrt (d n)
    field_simp [(sqrt_pos.mpr pos).ne']
  refine ⟨dg,scale,spread,?_⟩
  filter_upwards [dg.eventually_gt_atTop 0,spread.eventually (gt_mem_nhds (lt_add_one z))] with n dp cap
  linarith only [(div_lt_iff₀ (sqrt_pos.mpr dp)).mp cap]
end GTAll.Prescribed
