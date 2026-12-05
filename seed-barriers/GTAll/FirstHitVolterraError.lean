import GTAll.FirstHitOriginalMartingale
import GTAll.PrescribedFirstHitAbsoluteMean
namespace GTAll.Clocks
open MeasureTheory Set Filter Real Topology
open Classical

noncomputable def rowHitDrift (j : ℕ) (q u : ℝ) (z : (Fin j → ℝ) × ℕ) :=
  firstHitHazard j q (max 0 u)*(rowHitCount j u z-firstHitCDF j q (max 0 u))

theorem row_drift_measurable (j : ℕ) (q : ℝ) :
    Measurable (fun p : ℝ × ((Fin j → ℝ) × ℕ) => rowHitDrift j q p.1 p.2) := by
  have hits : MeasurableSet {p : ℝ × ((Fin j → ℝ) × ℕ) | p.2∈rowHit j p.1} := by
    rw [show {p : ℝ × ((Fin j → ℝ) × ℕ) | p.2∈rowHit j p.1}=
        {p | p.2.2=1} ∩ ⋃ i : Fin j,{p | p.2.1 i≤p.1} by ext;simp [first_hit_event_iff]]
    exact ((measurable_snd.comp measurable_snd) (measurableSet_singleton _)).inter
      (MeasurableSet.iUnion fun i => measurableSet_le ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)) measurable_fst)
  have count : Measurable (fun p : ℝ × ((Fin j → ℝ) × ℕ) => rowHitCount j p.1 p.2) :=
    measurable_const.ite hits measurable_const
  unfold rowHitDrift firstHitHazard firstHitCDF firstHitDensity
  fun_prop

theorem first_row_volterra_and_expected_uniform_error (j : ℕ) (ν : Measure ℕ) [IsProbabilityMeasure ν] (r : NNReal) :
    let P := clockRowLaw j ν
    let q := ν.real {1}
    let U := fun z => ∫ u in (0:ℝ)..r,|rowHitDrift j q u z|
    (∀ z,∀ t : NNReal,t≤r →
      let X := rowHitCount j t z
      let M := X-firstRowExposure j q t z
      M-(X-firstHitCDF j q t)=(∫ u in (0:ℝ)..t,rowHitDrift j q u z) ∧
        |M-(X-firstHitCDF j q t)|≤U z) ∧
    (∫ z,U z ∂P)≤2*(q*j)^2*r^2 := by
  intro P q U
  have qn : 0≤q := measureReal_nonneg
  have qu : q≤1 := measureReal_le_one
  have cap (u : ℝ) (z : (Fin j → ℝ) × ℕ) : |rowHitDrift j q u z|≤q*j := by
    let t := max 0 u
    have probs := (physical_first_hit_cdf_derivative j ν t).1 (le_max_left _ _)
    letI : IsProbabilityMeasure ((clockRowLaw j ν).map (firstOrdinaryHit j t)) := isProbabilityMeasure_map (first_ordinary_hit_measurable j t).aemeasurable
    have pn : 0≤firstHitCDF j q t := probs ▸ measureReal_nonneg
    have pu : firstHitCDF j q t≤1 := probs ▸ measureReal_le_one
    have ha := (physical_first_hit_hazard_bound j qn qu (le_max_left 0 u)).2
    unfold rowHitDrift
    rw [abs_mul,abs_of_nonneg ha.1]
    have err : |rowHitCount j u z-firstHitCDF j q t|≤1 := by
      by_cases hit : z∈rowHit j u <;> simp only [rowHitCount,Set.indicator_apply,hit,if_true,if_false] <;> exact abs_le.mpr ⟨by linarith,by linarith⟩
    exact (mul_le_mul_of_nonneg_left err ha.1).trans (by simpa only [mul_one] using ha.2)
  have di (z : (Fin j → ℝ) × ℕ) (a b : ℝ) : IntervalIntegrable (fun x => rowHitDrift j q x z) volume a b := by
    letI : IsFiniteMeasure (volume.restrict (uIoc a b)) := inferInstanceAs (IsFiniteMeasure (volume.restrict (Ioc (min a b) (max a b))))
    exact intervalIntegrable_iff.mpr ((integrable_const (q*j)).mono'
      ((row_drift_measurable j q).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable (.of_forall fun x => cap x z))
  have ri (z : (Fin j → ℝ) × ℕ) (t : ℝ) : IntervalIntegrable (fun x => firstRowRate j q x z) volume 0 t := by
    letI : IsFiniteMeasure (volume.restrict (uIoc 0 t)) := inferInstanceAs (IsFiniteMeasure (volume.restrict (Ioc (min 0 t) (max 0 t))))
    apply intervalIntegrable_iff.mpr
    apply (integrable_const (q*j)).mono' ((first_rate_measurable j q).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    exact .of_forall fun x => (abs_of_nonneg (first_rate_bounds j qn qu x z).1).le.trans (first_rate_bounds j qn qu x z).2
  constructor
  · intro z t tr X M
    have dcont : Continuous (firstHitDensity j q) := by unfold firstHitDensity;fun_prop
    have exactMean := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=(t:ℝ))
      (fun x _ => (physical_first_hit_cdf_derivative j ν x).2) (dcont.intervalIntegrable ..)
    have zero : firstHitCDF j q 0=0 := by simp [firstHitCDF]
    change (∫ x in (0:ℝ)..t,firstHitDensity j q x)=firstHitCDF j q t-firstHitCDF j q 0 at exactMean
    rw [zero,sub_zero] at exactMean
    have id : M-(X-firstHitCDF j q t)=(∫ x in (0:ℝ)..t,rowHitDrift j q x z) := by
      change _-_-(_-_)=_
      rw [←exactMean]
      simp only [sub_sub_sub_cancel_left,firstRowExposure]
      rw [←intervalIntegral.integral_sub (dcont.intervalIntegrable ..) (ri z t)]
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le t.coe_nonneg] at hx
      have den := (physical_first_hit_hazard_bound j qn qu hx.1).1
      have dens : firstHitHazard j q x*(1-firstHitCDF j q x)=firstHitDensity j q x :=
        div_mul_cancel₀ _ den.ne'
      by_cases hit : z∈rowHit j x <;> simp [rowHitDrift,firstRowRate,rowHitCount,Set.indicator_apply,hit,max_eq_right hx.1] <;> linarith only [dens]
    refine ⟨id,?_⟩
    rw [id]
    exact (intervalIntegral.norm_integral_le_integral_norm t.coe_nonneg).trans
      (intervalIntegral.integral_mono_interval le_rfl t.coe_nonneg tr (.of_forall fun _ => abs_nonneg _) (di z 0 r).norm)
  · let I := Ioc (0:ℝ) (r:ℝ)
    have joint : Integrable (fun p : ℝ × ((Fin j → ℝ) × ℕ) => |rowHitDrift j q p.1 p.2|) ((volume.restrict I).prod P) :=
      (integrable_const (q*j)).mono' (row_drift_measurable j q).abs.aestronglyMeasurable
        (.of_forall fun p => (abs_of_nonneg (abs_nonneg _)).le.trans (cap p.1 p.2))
    change (∫ z,(∫ x in (0:ℝ)..r,|rowHitDrift j q x z|) ∂P)≤_
    simp_rw [intervalIntegral.integral_of_le r.coe_nonneg]
    rw [←integral_integral_swap joint]
    have localPrice (u : ℝ) (hu : u∈I) : (∫ z,|rowHitDrift j q u z| ∂P)≤2*(q*j)^2*r := by
      have h := (first_hit_absolute_mean j ν hu.1.le).2
      have ha := (physical_first_hit_hazard_bound j qn qu hu.1.le).2
      have co (z) : rowHitCount j u z=(if firstOrdinaryHit j u z then (1:ℝ) else 0) := by simp [rowHitCount,rowHit,Set.indicator_apply]
      simp only [rowHitDrift,max_eq_right hu.1.le,abs_mul,abs_of_nonneg ha.1,integral_const_mul,co]
      calc _ ≤ (q*j)*(2*q*j*u) := mul_le_mul ha.2 h (integral_nonneg fun _ => abs_nonneg _) (mul_nonneg qn (Nat.cast_nonneg _))
           _ ≤ (q*j)*(2*q*j*(r:ℝ)) := by gcongr;exact hu.2
           _ = _ := by ring
    calc _ ≤ ∫ _ in I,2*(q*j)^2*(r:ℝ) := setIntegral_mono_on joint.integral_prod_left (integrable_const _) measurableSet_Ioc localPrice
         _ = _ := by rw [setIntegral_const];simp [I,Real.volume_real_Ioc_of_le r.coe_nonneg,smul_eq_mul];ring
end GTAll.Clocks
