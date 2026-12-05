import GTAll.ReferenceShiftedBudgetRoom
import GTAll.AnnealedWindowScales
import GTAll.AnnealedVanishingLocalizationCosts
namespace GTAll.Quenched
open Set Filter Topology MeasureTheory Real GTAll.Marks GTAll.ERCenter

/-- At every fixed test cut the paper's rounded, selected seed budget is
admissible with probability tending to one. Its actual coordinate about
the selected center converges to that very cut, even after clipping. -/
theorem observed_shifted_prefix_coordinates {d : ℕ → ℝ} {c qmin B : ℝ} (y : ℝ) (cp : 0<c) (qp : 0<qmin)
    (Bp : 0<B) (largeB : 4<(B*qmin/2)*(1/(2*c))^2)
    (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0))
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (μ : ℕ → Measure Bool) [∀ n,IsProbabilityMeasure (μ n)]
    (label : ∀ᶠ n in atTop,(ν n).real {1}=(1-c/d n)/d n) (edge : ∀ᶠ n in atTop,(μ n).real {true}=d n/n)
    (two : ∀ᶠ n in atTop,qmin≤(ν n).real {2}) :
    let P := referenceEnvironmentLaw ν μ
    let l := environmentFilter P
    let N (i : EnvironmentPoint) := (i.1:ℝ)
    let D (i : EnvironmentPoint) := d i.1
    let q (i : EnvironmentPoint) := (ν i.1).real {2}
    let v (i : EnvironmentPoint) := projectedCoefficients c (D i) (q i) i
    let k (i : EnvironmentPoint) := (selectedCenter (v i) (N i) (D i) B).1
    let w i := sqrt (N i/(q i*(D i)^3))
    let a (i : EnvironmentPoint) := min ⌊k i+y*w i⌋₊ i.1
    (∀ᶠ i in l,0≤k i+y*w i ∧ ⌊k i+y*w i⌋₊ ≤ i.1) ∧
      Tendsto (fun i => ((a i:ℝ)-k i)/w i) l (𝓝 y) := by
  intro P l N D q v k w a
  let h (i : EnvironmentPoint) := c^2*N i/(q i*(D i)^4)
  have idx := environment_index_tendsto P
  obtain ⟨dg,_,d3⟩ := component_window_rates pos lower upper
  have kscale := (original_reference_center_scales cp qp Bp largeB pos lower upper ν μ label edge two).2.2.1
  have wide := width_inverse_limit (d:=d) (q:=fun n => (ν n).real {2})
    (pos.mono fun n dp => ⟨dp.le,measureReal_nonneg,measureReal_le_one⟩) d3
  have test := ((tendsto_const_mul_atTop_of_pos (sq_pos_of_pos cp)).mpr dg).eventually_ge_atTop (4*|y|)
  have top := ((tendsto_const_mul_atTop_of_pos qp).mpr ((tendsto_pow_atTop (by decide : 4≠0)).comp dg)).eventually_ge_atTop (2*c^2)
  have row : ∀ᶠ i in l,(0≤k i+y*w i ∧ ⌊k i+y*w i⌋₊ ≤ i.1) ∧ |((a i:ℝ)-k i)/w i-y|≤(w i)⁻¹ := by
    filter_upwards [kscale.eventually (lt_mem_nhds (by norm_num : (1/2:ℝ)<1)),
      kscale.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2)),idx.eventually test,idx.eventually top,
      idx.eventually two,idx.eventually (dg.eventually_ge_atTop 1),idx.eventually (window_seventh_power pos upper),
      idx.eventually_gt_atTop 0] with i small large test' top' floorq d1 n7 np
    have dp : 0<D i := zero_lt_one.trans_le d1
    have hp : 0<h i := div_pos (mul_pos (sq_pos_of_pos cp) (by dsimp [N]; exact_mod_cast np)) (mul_pos (qp.trans_le floorq) (pow_pos dp 4))
    change 1/2<k i/(h i/2) at small
    change k i/(h i/2)<2 at large
    obtain ⟨non,legal,er⟩ := shifted_reference_budget_room (n:=i.1) (k:=k i) d1 (qp.trans_le floorq) measureReal_le_one n7 test'
      (top'.trans (mul_le_mul_of_nonneg_right floorq (pow_nonneg dp.le 4)))
      (by linarith only [(lt_div_iff₀ (half_pos hp)).mp small]) (by linarith only [(div_lt_iff₀ (half_pos hp)).mp large])
    exact ⟨⟨non,legal⟩,er⟩
  refine ⟨row.mono fun _ h' => h'.1,Metric.tendsto_nhds.mpr ?_⟩
  intro ε ep
  filter_upwards [row,idx.eventually (wide.eventually (gt_mem_nhds ep))] with i good small
  rw [Real.dist_eq]
  exact good.2.trans_lt small
end GTAll.Quenched
