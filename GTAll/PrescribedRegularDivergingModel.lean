import GTAll.PrescribedEighthRootRegularFiller
import GTAll.PrescribedTwoThresholdPopulation
import GTAll.PrescribedPopulationDivergingSlope
import GTAll.PrescribedTwoClassDeficitLimit
import GTAll.PrescribedWindowMaximizer
namespace GTAll.Prescribed
open Filter Topology Real Set MeasureTheory GTAll.ERCenter

/-- Construct complete graphical populations and original threshold laws
at all sizes whose Brownian slopes diverge to positive infinity. Their
primitive hypotheses suffice to fill any omitted sizes of an array. -/
theorem regular_diverging_population_model (c q : ℝ) (cp : 0<c) (qp : 0<q) (q1 : q<1) :
    let j := eighthRegularList
    let d (n : ℕ) : ℝ := eighthDegree n
    let ν (n : ℕ) := twoThresholdPopulation c (d n)
    let g (n : ℕ) := thresholdCDF (ν n)
    (∀ n,listGraphical (j n)) ∧ Tendsto d atTop atTop ∧ Tendsto (fun n : ℕ => d n^4/n) atTop (𝓝 0) ∧
    (∀ᶠ n in atTop,(∀ i,0<j n i) ∧ mean (fun i => (j n i:ℝ))=d n ∧ ∀ i,|(j n i:ℝ)-d n|≤0*sqrt (d n)) ∧
    (∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n ∧ q≤(ν n).real {2}) ∧
    Tendsto (fun n : ℕ => b (j n) (d n) (g n)*brownianSeedUnit n (K (j n) (d n) (g n))) atTop atTop := by
  intro j d ν g
  obtain ⟨dg,room,sparse,ratio⟩ := eighth_regular_scales
  have atoms := two_threshold_population_atoms c q q1 d dg
  have exactD : ∀ᶠ n in atTop,(∀ i,0<j n i) ∧ mean (fun i => (j n i:ℝ))=d n ∧ ∀ i,|(j n i:ℝ)-d n|≤0*sqrt (d n) := by
    filter_upwards [room,eventually_gt_atTop (0:ℕ)] with n good hn
    have nz : (n:ℝ)≠0 := Nat.cast_ne_zero.mpr hn.ne'
    simp only [j,eighthRegularList,if_pos good.2,d,good.1,forall_const,sub_self,abs_zero,zero_mul,le_refl,and_true,true_and]
    unfold mean
    simp [nsmul_eq_mul,nz]
  refine ⟨eighth_regular_graphical,dg,sparse,exactD,atoms,?_⟩
  let β := q/2
  obtain ⟨lo,_,_,lp,_,_,coef⟩ := true_prescribed_maximizer c 0 q β qp (half_pos qp) (half_lt_self qp) ((half_lt_self qp).trans q1)
  have pos : ∀ᶠ n in atTop,0<d n ∧ 0<K (j n) (d n) (g n) ∧ K (j n) (d n) (g n)/d n^2≤4 := by
    filter_upwards [dg.eventually coef,exactD,atoms,eventually_gt_atTop (0:ℕ),dg.eventually_gt_atTop 0] with n model deg atom np dp
    have bounds := model n np (j n) deg.1 deg.2.1 deg.2.2 (ν n) atom.1 atom.2.1 atom.2.2
    exact ⟨dp,(mul_pos lp (sq_pos_of_pos dp)).trans_le bounds.1,(div_le_iff₀ (sq_pos_of_pos dp)).mpr bounds.2.1⟩
  have deficit : ∀ᶠ n in atTop,b (j n) (d n) (g n)=(c+1-(0:ℝ))/d n+c*(0-1)/d n^2 := by
    filter_upwards [exactD,atoms,eventually_gt_atTop (0:ℕ),pos] with n deg atom hn valid
    letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    have law := (threshold_law_of_atoms (ν n) atom.1 atom.2.1 atom.2.2).1
    have data : ListData c 0 q (d n) (j n) (g n) := ⟨deg.1,deg.2.1,deg.2.2,law.zero,law.support,
      (fun _ _ h => measureReal_mono (Iic_subset_Iic.mpr h)),law.first,law.second⟩
    have zero (i) : (j n i:ℝ)-d n=0 := abs_nonpos_iff.mp (by simpa only [zero_mul] using deg.2.2 i)
    simpa only [zero,zero_pow (by decide : 2≠0),mean,Finset.sum_const_zero,mul_zero,zero_div] using (variance_deficit data valid.1).2.2
  have lim := linear_deficit_from_variance_limit c d (fun _ => (0:ℝ)) (fun n => b (j n) (d n) (g n)) dg tendsto_const_nhds deficit
  exact divergent_population_slope_from_moments d _ _ (by linarith only [cp] : 0<c+1-0) (by norm_num : (0:ℝ)<4) pos lim ratio
end GTAll.Prescribed
