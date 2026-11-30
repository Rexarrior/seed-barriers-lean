import GTAll.ReferenceOriginalFourthTight
import GTAll.QueueOrdinaryLabels

namespace GTAll.Quenched
open MeasureTheory Finset Filter Topology Real GTAll.Marks Classical

/-- The actual normalized largest component weight tends to zero in
probability. The fourth component sum pays simultaneously for every component,
and hence for every unseeded subset chosen after observing the graph. -/
theorem original_reference_max_weight {d : ℕ → ℝ} {c qmin : ℝ} (cp : 0<c) (qp : 0<qmin)
    (pos : ∀ᶠ n in atTop,0<d n)
    (low : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (high : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0))
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (μ : ℕ → Measure Bool) [∀ n,IsProbabilityMeasure (μ n)]
    (label : ∀ᶠ n in atTop,(ν n).real {1}=(1-c/d n)/d n) (edge : ∀ᶠ n in atTop,(μ n).real {true}=d n/n)
    (two : ∀ᶠ n in atTop,qmin≤(ν n).real {2}) (α : EnvironmentPoint → ℝ) :
    let l := environmentFilter (referenceEnvironmentLaw ν μ)
    let w (i : EnvironmentPoint) := sqrt (i.1/((ν i.1).real {2}*(d i.1)^3))
    let H (i : EnvironmentPoint) := (graph i.2.2).induce {v | i.2.1 v=1}
    Tendsto (fun i : EnvironmentPoint => α i/(c/d i.1)) l (𝓝 1) →
      ∀ e>0,∀ᶠ i : EnvironmentPoint in l,∀ v : (H i).ConnectedComponent,
        |α i*((ordinaryBlock i.2.1 (H i) v).card:ℝ)/w i|<e := by
  intro l w H slope e ep
  let P := referenceEnvironmentLaw ν μ
  let idx := environment_index_tendsto P
  let r (n : ℕ) := (d n)^6/n
  have dg := (component_window_rates pos low high).1
  have seven (n : ℕ) : ((n:ℝ)^((7:ℝ)⁻¹))^7=(n:ℝ) := rpow_inv_natCast_pow (Nat.cast_nonneg n) (by decide)
  have h7 : Tendsto (fun n : ℕ => (d n)^7/n) atTop (𝓝 0) := by
    simpa only [div_pow,seven,zero_pow (by decide : 7≠0)] using high.pow 7
  have h6 : Tendsto r atTop (𝓝 0) := by
    have x := h7.mul ((tendsto_inv_atTop_zero (𝕜:=ℝ)).comp dg)
    rw [zero_mul] at x
    apply x.congr'
    filter_upwards [pos] with n dp
    change d n^7/n*(d n)⁻¹=d n^6/n
    rw [pow_succ (d n) 6]
    calc (d n^6*d n)/(n:ℝ)*(d n)⁻¹=(d n^6/n)*(d n*(d n)⁻¹) := by ring
         _ = _ := by rw [mul_inv_cancel₀ dp.ne',mul_one]
  have small := original_fourth_times_vanishing cp qp pos low high ν μ label edge two r
    (pos.mono fun n h => div_nonneg (pow_nonneg h.le 6) (Nat.cast_nonneg n)) h6
  have faclim := (slope.pow 4).mul_const (c^4)
  have cost := faclim.mul small
  rw [mul_zero] at cost
  filter_upwards [cost.eventually (gt_mem_nhds (pow_pos ep 4)),idx.eventually pos,idx.eventually two,
    idx.eventually_gt_atTop 0] with i paid dp lower np
  let n := (i.1:ℝ)
  let D := d i.1
  let q := (ν i.1).real {2}
  have nr : 0<n := by dsimp [n]; exact_mod_cast np
  have qpos : 0<q := qp.trans_le lower
  have q1 : q≤1 := measureReal_le_one
  have wp : 0<w i := sqrt_pos.mpr (div_pos nr (mul_pos qpos (pow_pos dp 3)))
  have ww : (w i)^2=n/(q*D^3) := sq_sqrt (div_pos nr (mul_pos qpos (pow_pos dp 3))).le
  intro v
  let z := ((ordinaryBlock i.2.1 (H i) v).card:ℝ)
  have row : z^4≤empiricalPower 4 i := by
    let mass (x : (H i).ConnectedComponent) := ((ordinaryBlock i.2.1 (H i) x).card:ℝ)^4
    have sumId : (∑ x,mass x)=empiricalPower 4 i := by
      apply Eq.trans _ (ordinary_blocks_power i.2.1 (H i) 4)
      apply sum_congr _ (fun _ _ => rfl)
      exact congrArg (fun inst : Fintype (H i).ConnectedComponent => @Finset.univ _ inst) (Subsingleton.elim _ _)
    exact (single_le_sum (f:=mass) (fun x _ => pow_nonneg (Nat.cast_nonneg _) 4) (mem_univ v)).trans_eq sumId
  have scale : |α i*z/w i|^4=(α i/(c/D))^4*c^4*(r i.1*z^4/(n*D^4))*q^2 := by
    rw [(show Even (4:ℕ) by decide).pow_abs (α i*z/w i),div_pow,show (w i)^4=((w i)^2)^2 by ring,ww]
    dsimp only [r,D,n]; field_simp [dp.ne',nr.ne',qpos.ne',cp.ne']; ring
  have nz : 0≤r i.1 := div_nonneg (by positivity) nr.le
  have denom : 0≤n*D^4 := mul_nonneg nr.le (by positivity)
  have ineq := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left row nz) denom
  change (α i/(c/D))^4*c^4*(r i.1*empiricalPower 4 i/(n*D^4))<e^4 at paid
  apply lt_of_not_ge
  intro h
  have larger := pow_le_pow_left₀ ep.le h 4
  rw [scale] at larger
  have lhs := mul_le_of_le_one_right
    (show 0≤(α i/(c/D))^4*c^4*(r i.1*z^4/(n*D^4)) by positivity) (pow_le_one₀ qpos.le q1 (n:=2))
  have factor : 0≤(α i/(c/D))^4*c^4 := by positivity
  linarith only [larger,lhs,mul_le_mul_of_nonneg_left ineq factor,paid]

end GTAll.Quenched
