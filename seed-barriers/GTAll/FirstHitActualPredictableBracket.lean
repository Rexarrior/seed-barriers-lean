import GTAll.FirstHitQuadraticMartingale
import GTAll.PhysicalPredictableVersion
namespace GTAll.Clocks
open MeasureTheory Set Filter Real Topology
open Classical

theorem first_row_exposure_increments (j : ℕ) {q : ℝ} (qn : 0≤q) (qu : q≤1) (z : (Fin j → ℝ) × ℕ)
    (s t : NNReal) (st : s≤t) :
    0≤firstRowExposure j q t z-firstRowExposure j q s z ∧
    firstRowExposure j q t z-firstRowExposure j q s z≤(q*j)*((t:ℝ)-(s:ℝ)) := by
  have ri (a b : NNReal) (ab : a≤b) : IntervalIntegrable (fun x => firstRowRate j q x z) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (show (a:ℝ)≤b from ab)]
    apply (integrable_const (q*j)).mono' ((first_rate_measurable j q).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    exact .of_forall fun x => (abs_of_nonneg (first_rate_bounds j qn qu x z).1).le.trans (first_rate_bounds j qn qu x z).2
  have add := intervalIntegral.integral_add_adjacent_intervals (ri 0 s (zero_le _)) (ri s t st)
  have diff : firstRowExposure j q t z-firstRowExposure j q s z=∫ x in (s:ℝ)..t,firstRowRate j q x z := by
    dsimp only [firstRowExposure];change (∫ x in (0:ℝ)..s,_) + _ = (∫ x in (0:ℝ)..t,_) at add;linarith only [add]
  rw [diff]
  have non := intervalIntegral.integral_nonneg (μ:=volume) (show (s:ℝ)≤t from st) fun x _ => (first_rate_bounds j qn qu x z).1
  refine ⟨non,?_⟩
  have bound := intervalIntegral.norm_integral_le_of_norm_le_const (a:=(s:ℝ)) (b:=(t:ℝ)) (C:=q*j)
    (f:=fun x => firstRowRate j q x z) (fun x _ => (abs_of_nonneg (first_rate_bounds j qn qu x z).1).le.trans (first_rate_bounds j qn qu x z).2)
  simpa only [Real.norm_eq_abs,abs_of_nonneg non,abs_of_nonneg (sub_nonneg.mpr (show (s:ℝ)≤t from st))] using bound

/-- On the row law with its actual hidden threshold, the same compensator is
the continuous predictable bracket of its compensated first-arrival count. -/
theorem original_row_first_hit_predictable_bracket (j : ℕ) (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    let f := rowHitFiltration j
    let q := ν.real {1}
    let P := clockRowLaw j ν
    let A := fun (t : NNReal) => firstRowExposure j q t
    let M := fun (t : NNReal) z => rowHitCount j t z-A t z
    Martingale M f P ∧ Martingale (fun t z => (M t z)^2-A t z) f P ∧
      Measurable[physicalPredictableSpace f] (fun p : NNReal × ((Fin j → ℝ) × ℕ) => A p.1 p.2) ∧
      (∀ z,A 0 z=0 ∧ Continuous (fun t => A t z) ∧ Monotone (fun t => A t z)) := by
  intro f q P A M
  have qn : 0≤q := measureReal_nonneg
  have qu : q≤1 := measureReal_le_one
  have L : 0≤q*j := mul_nonneg qn (Nat.cast_nonneg _)
  have diff := first_row_exposure_increments j qn qu
  have ad : Adapted f A := fun t => first_exposure_observed ..
  have im : Adapted f (fun (t : NNReal) => rowHitCount j t) := fun _ => stronglyMeasurable_const.indicator (first_hit_observed_at j le_rfl)
  have ii (t : NNReal) : Integrable (rowHitCount j t) P := (integrable_const _).indicator (f.le t _ (first_hit_observed_at j le_rfl))
  have zero (z) : A 0 z=0 := by simp [A,firstRowExposure]
  have paths (z) : A 0 z=0 ∧ Continuous (fun t => A t z) ∧ Monotone (fun t => A t z) := by
    have mono : Monotone (fun t => A t z) := fun s t st => sub_nonneg.mp (diff z s t st).1
    let K : NNReal := ⟨q*j,L⟩
    have lc : LipschitzWith K (fun t => A t z) := by
      apply LipschitzWith.of_dist_le_mul
      intro s t
      wlog st : t≤s generalizing s t
      · rw [dist_comm (A s z),dist_comm s]
        exact this t s (le_of_not_ge st)
      rw [Real.dist_eq,NNReal.dist_eq,abs_of_nonneg (sub_nonneg.mpr (mono st)),abs_of_nonneg (sub_nonneg.mpr (show (t:ℝ)≤s from st))]
      exact (diff z t s st).2
    exact ⟨zero z,lc.continuous,mono⟩
  have mart : Martingale M f P := actual_row_hit_martingale j ν
  have bin (z) (t : NNReal) : rowHitCount j t z=0 ∨ rowHitCount j t z=1 := by
    by_cases on : z∈rowHit j t <;> simp [rowHitCount,Set.indicator_apply,on]
  have bm (z) : Monotone fun (t : NNReal) => rowHitCount j t z := by
    intro s t st
    by_cases on : z∈rowHit j s
    · obtain ⟨lab,i,le⟩ := (first_hit_event_iff ..).mp on
      have later := (first_hit_event_iff j t z).mpr ⟨lab,i,le.trans (show (s:ℝ)≤t from st)⟩
      simp [rowHitCount,Set.indicator_apply,on,later]
    · rcases bin z t with a|a <;> simp [a,rowHitCount,Set.indicator_apply,on] at * <;> split <;> norm_num
  have mBound (t : NNReal) (z) : |M t z|≤1+(q*j)*t := by
    have bounds := diff z 0 t (zero_le _)
    change 0≤A t z-A 0 z ∧ A t z-A 0 z≤q*j*((t:ℝ)-0) at bounds
    rw [zero,sub_zero,sub_zero] at bounds
    change |rowHitCount j t z-A t z|≤_
    rcases bin z t with a|a <;> rw [a] <;> apply abs_le.mpr <;>
      constructor <;> linarith only [bounds.1,bounds.2,mul_nonneg L t.coe_nonneg]
  have sq (t u) : Integrable (fun z => M t z*M u z) P := by
    apply (integrable_const ((1+(q*j)*t)*(1+(q*j)*u))).mono'
      ((mart.integrable t).aestronglyMeasurable.mul (mart.integrable u).aestronglyMeasurable)
    exact .of_forall fun z => (abs_mul _ _).le.trans (mul_le_mul (mBound t z) (mBound u z) (abs_nonneg _) (by positivity))
  refine ⟨mart,one_jump_compensated_square P f _ A im ii bin bm _ L diff mart sq,?_,paths⟩
  have eq (p : NNReal × ((Fin j → ℝ) × ℕ)) : A p.1 p.2=(pastSup A p).toReal :=
    (past_sup_recovers_continuous A p.2 (paths p.2).1 (paths p.2).2.1 (paths p.2).2.2 p.1).symm
  rw [funext eq]
  exact ENNReal.measurable_toReal.comp (past_sup_predictable f ad)
end GTAll.Clocks
