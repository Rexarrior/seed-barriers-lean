import GTAll.FirstHitObservableRate
import Mathlib.Probability.Martingale.Basic
namespace GTAll.Clocks
open MeasureTheory Set Finset Filter Topology Real
open Classical

noncomputable def rowHitFiltration (j : ℕ) :
    Filtration NNReal (inferInstance : MeasurableSpace ((Fin j → ℝ) × ℕ)) where
  seq t := firstHitHistory j t
  mono' _ _ h := (firstHitHistory j).mono h
  le' t := (firstHitHistory j).le t

noncomputable def rowHitCount (j : ℕ) (t : ℝ) :=
  (rowHit j t).indicator (fun _ => (1:ℝ))

theorem actual_row_hit_martingale (j : ℕ) (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    let P := clockRowLaw j ν
    let q := ν.real {1}
    Martingale (fun (t : NNReal) z => rowHitCount j t z-firstRowExposure j q t z) (rowHitFiltration j) P := by
  intro P q
  have qn : 0≤q := measureReal_nonneg
  have qu : q≤1 := measureReal_le_one
  have nb (u z) : ‖firstRowRate j q u z‖≤q*j := by
    rw [Real.norm_eq_abs,abs_of_nonneg (first_rate_bounds j qn qu u z).1]
    exact (first_rate_bounds j qn qu u z).2
  have im (t : NNReal) : StronglyMeasurable[rowHitFiltration j t] (rowHitCount j t) :=
    stronglyMeasurable_const.indicator (first_hit_observed_at j le_rfl)
  have am (t : NNReal) : StronglyMeasurable[rowHitFiltration j t] (firstRowExposure j q t) := first_exposure_observed ..
  have ad : Adapted (rowHitFiltration j) (fun t z => rowHitCount j t z-firstRowExposure j q t z) :=
    fun t => (im t).sub (am t)
  have ii (t : NNReal) : Integrable (rowHitCount j t) P := (integrable_const _).indicator
    ((rowHitFiltration j).le t _ (first_hit_observed_at j le_rfl))
  have ai (t : NNReal) : Integrable (firstRowExposure j q t) P := by
    apply (integrable_const (q*j*|((t:ℝ)-0)|)).mono' ((am t).mono ((rowHitFiltration j).le t)).aestronglyMeasurable
    exact .of_forall fun z => intervalIntegral.norm_integral_le_of_norm_le_const fun x _ => nb x z
  have ri (z) (s t : ℝ) : IntervalIntegrable (fun x => firstRowRate j q x z) volume s t := by
    letI : IsFiniteMeasure (volume.restrict (uIoc s t)) := inferInstanceAs (IsFiniteMeasure (volume.restrict (Ioc (min s t) (max s t))))
    apply intervalIntegrable_iff.mpr
    exact (integrable_const (q*j)).mono' ((first_rate_measurable j q).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable (.of_forall fun x => nb x z)
  have raw u : MeasurableSet (rowHit j u) := (first_ordinary_hit_measurable j u) (measurableSet_singleton _)
  refine ⟨ad,?_⟩
  intro s t st
  apply EventuallyEq.symm
  apply ae_eq_condExp_of_forall_setIntegral_eq ((rowHitFiltration j).le s) ((ii t).sub (ai t))
    (fun _ _ _ => ((ii s).sub (ai s)).integrableOn) _ (ad s).aestronglyMeasurable
  intro A past _
  have inc : rowHit j s ⊆ rowHit j t := by
    intro z h
    obtain ⟨one,i,hit⟩ := (first_hit_event_iff ..).mp h
    exact (first_hit_event_iff ..).mpr ⟨one,i,hit.trans (show (s:ℝ)≤t from st)⟩
  have count (u : NNReal) : (∫ z in A,rowHitCount j u z ∂P)=P.real (A ∩ rowHit j u) := by
    rw [rowHitCount,setIntegral_indicator (raw _),setIntegral_const];simp
  have subA : A ∩ rowHit j s⊆A ∩ rowHit j t := inter_subset_inter_right A inc
  have bal := physical_first_hit_integrated_intensity j ν s.coe_nonneg (show (s:ℝ)≤t from st) A past
  let I := Ioc (s:ℝ) (t:ℝ)
  have joint : Integrable (fun p : ℝ × ((Fin j → ℝ) × ℕ) => firstRowRate j q p.1 p.2) ((volume.restrict I).prod (P.restrict A)) :=
    (integrable_const (q*j)).mono' (first_rate_measurable j q).aestronglyMeasurable (.of_forall fun p => nb p.1 p.2)
  have expDiff (z) : firstRowExposure j q t z-firstRowExposure j q s z=∫ x in I,firstRowRate j q x z := by
    have add := intervalIntegral.integral_add_adjacent_intervals (ri z 0 s) (ri z s t)
    rw [intervalIntegral.integral_of_le (show (s:ℝ)≤t from st)] at add
    dsimp only [firstRowExposure,I];linarith only [add]
  have rmean (u : ℝ) (un : 0≤u) : (∫ z in A,firstRowRate j q u z ∂P)=P.real (A ∩ (rowHit j u)ᶜ)*firstHitHazard j q u := by
    rw [show firstRowRate j q u=(rowHit j u)ᶜ.indicator (fun _ => firstHitHazard j q u) by
          funext z;by_cases hit : z∈rowHit j u <;> simp [firstRowRate,Set.indicator_apply,hit,max_eq_right un],
        setIntegral_indicator (raw _).compl,setIntegral_const,smul_eq_mul]
  have delta : (∫ z in A,firstRowExposure j q t z ∂P)-(∫ z in A,firstRowExposure j q s z ∂P)=P.real (A ∩ (rowHit j t \ rowHit j s)) := by
    rw [←integral_sub (ai t).integrableOn (ai s).integrableOn]
    simp_rw [expDiff]
    rw [←integral_integral_swap joint]
    rw [bal,intervalIntegral.integral_of_le (show (s:ℝ)≤t from st)]
    exact setIntegral_congr_fun measurableSet_Ioc fun x hx => rmean x (s.coe_nonneg.trans hx.1.le)
  have dif : P.real (A ∩ (rowHit j t \ rowHit j s))=P.real (A ∩ rowHit j t)-P.real (A ∩ rowHit j s) := by
    rw [←measureReal_diff subA (((rowHitFiltration j).le s A past).inter (raw _))]
    congr 1;ext; simp only [mem_inter_iff,mem_diff];tauto
  simp only [Pi.sub_apply]
  rw [integral_sub (ii s).integrableOn (ai s).integrableOn,integral_sub (ii t).integrableOn (ai t).integrableOn,count,count]
  linarith only [delta,dif]
end GTAll.Clocks
