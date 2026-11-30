import GTAll.PrescribedTwoClassGeometry
import GTAll.PrescribedEmpiricalClassScales
import GTAll.PrescribedFifthRootFillerScale
import GTAll.PrescribedFiniteSlopeParameters
import GTAll.PrescribedNearRegularCurvature
import GTAll.PrescribedTwoClassDeficitLimit
import GTAll.PrescribedFillerThresholdLimit
import GTAll.PrescribedPopulationSlopeUnits
import GTAll.PrescribedSequentialPopulationRow
namespace GTAll.Prescribed
open Filter Topology Real Set MeasureTheory GTAll.ERCenter

/-- Genuine admissible graphical list and independent threshold distribution
at every integer population, realizing any target finite signed slope. -/
theorem finite_slope_population_model (c q ℓ : ℝ) (cp : 0<c) (q1 : q<1) :
    ∃ C : ℝ,∃ r : (∀ n,WindowPopulation n),Tendsto (fun n => (r n).d) atTop atTop ∧
    Tendsto (fun n : ℕ => (r n).d^4/n) atTop (𝓝 0) ∧
    (∀ᶠ n in atTop,(r n).valid c C q) ∧ Tendsto (fun n => (r n).slope) atTop (𝓝 ℓ) := by
  obtain ⟨s,z,sp,zn,tune⟩ := finite_slope_filler_parameters c ℓ cp
  let t (n : ℕ) := (n:ℝ)^((5:ℝ)⁻¹)
  have tg : Tendsto t atTop atTop := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<(5:ℝ)⁻¹)).comp tendsto_natCast_atTop_atTop
  have tUnit : Tendsto (fun n => t n/t n) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' ((tg.eventually_gt_atTop 0).mono fun _ p => (div_self p.ne').symm)
  have ts := (fifth_root_population_scale t zero_lt_one tUnit).2.2.2
  let m n := roundedClassCenter (t n) s
  let h n := roundedClassSpread (m n) z
  let S (n : ℕ) : ℝ := (2*m n:ℕ)
  let D (n : ℕ) : ℝ := (2*h n:ℕ)
  let j n := fillerDegree n (m n-h n) (m n+h n)
  let d n := mean (fun i => (j n i:ℝ))
  let ν n := twoThresholdPopulation c (d n)
  let g n := thresholdCDF (ν n)
  let C := 2*(z+1)
  let V n := mean (fun i => ((j n i:ℝ)-d n)^2)
  obtain ⟨sg,base,dev,narrow,room⟩ := rounded_class_scales t sp zn tg ts
  have geo := room.mono fun n hroom => two_class_geometry n (m n) (h n) hroom.1 hroom.2
  obtain ⟨dg,scale,spread,envelope⟩ := empirical_class_scales S D d t s z sg base dev narrow (geo.mono fun _ hrow => hrow.2.1)
  obtain ⟨_,pop,sparse,_⟩ := fifth_root_population_scale d sp scale
  have dp := dg.eventually_gt_atTop 0
  have atoms := two_threshold_population_atoms c q q1 d dg
  have valid : ∀ᶠ n in atTop,(∀ i,0<j n i) ∧ ∀ i,|(j n i:ℝ)-d n|≤C*sqrt (d n) :=
    (geo.and envelope).mono fun n hrow => ⟨hrow.1.1,fun i => (hrow.1.2.2.1 i).trans hrow.2⟩
  have variance := half_population_variance_limit d D V z dp spread (geo.mono fun _ hrow => hrow.2.2.2)
  have deficit : ∀ᶠ n in atTop,b (j n) (d n) (g n)=(c+1-V n/d n)/d n+c*(V n/d n-1)/d n^2 := by
    filter_upwards [valid,atoms,dp,eventually_gt_atTop (0:ℕ)] with n ok atom pos hn
    letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    have law := (threshold_law_of_atoms (ν n) atom.1 atom.2.1 atom.2.2).1
    have data : ListData c C q (d n) (j n) (g n) := ⟨ok.1,rfl,ok.2,law.zero,law.support,
      (fun _ _ sub => measureReal_mono (Iic_subset_Iic.mpr sub)),law.first,law.second⟩
    exact (variance_deficit data pos).2.2
  have first := linear_deficit_from_variance_limit c d (fun n => V n/d n) _ dg variance deficit
  have sqgrow : Tendsto (fun n => sqrt (d n)) atTop atTop := by
    simpa only [sqrt_eq_rpow,Function.comp_def] using (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp dg
  have narrow' : Tendsto (fun n => (C*sqrt (d n))/d n) atTop (𝓝 0) := by
    have lim : Tendsto (fun n => C/sqrt (d n)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop sqgrow
    refine lim.congr' (dp.mono fun n pos => ?_)
    rw [←Real.sq_sqrt pos.le]
    simp only [Real.sqrt_sq (sqrt_nonneg _)]
    field_simp [(sqrt_pos.mpr pos).ne']
    exact ((mul_assoc C (sqrt (d n)) (sqrt (d n))).trans (congrArg (C * ·) (Real.mul_self_sqrt pos.le))).symm
  have second := near_regular_curvature_limit j d (fun n => C*sqrt (d n)) g 1 dg narrow'
    (valid.mono fun n v => ⟨rfl,v.2⟩) (filler_second_difference_limit c d dg)
  have positive : ∀ᶠ n in atTop,0<d n ∧ 0<K (j n) (d n) (g n) := by
    filter_upwards [dp,second.eventually (lt_mem_nhds zero_lt_one)] with n p k
    exact ⟨p,by simpa only [zero_mul] using (lt_div_iff₀ (sq_pos_of_pos p)).mp k⟩
  have slope := finite_population_slope_from_moments d _ _ (one_div_pos.mpr (pow_pos sp 5)) zero_lt_one positive first pop second
  rw [tune] at slope
  let r (n : ℕ) : WindowPopulation n := ⟨j n,filler_degree_graphical n _ _,d n,⟨ν n,inferInstance⟩⟩
  refine ⟨C,r,dg,sparse,?_,slope⟩
  exact (valid.and atoms).mono fun _ both => ⟨both.1.1,rfl,both.1.2,both.2⟩
end GTAll.Prescribed
