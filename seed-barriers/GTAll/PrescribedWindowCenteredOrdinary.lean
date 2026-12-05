import GTAll.PrescribedWindowOrdinarySupremum
import GTAll.PrescribedWindowPhysicalOrdinary

namespace GTAll.Clocks
open MeasureTheory Finset GTAll.ClockMargins GTAll.Path

noncomputable def ordinaryMean (j : ℕ) (ν : Measure ℕ) (u : ℝ) :=
  ∫ w,ordinaryLoss j u w ∂clockRowLaw j ν

theorem ordinary_mean_bounds (j : ℕ) (ν : Measure ℕ) [IsProbabilityMeasure ν] (u : ℝ) :
    Integrable (ordinaryLoss j u) (clockRowLaw j ν) ∧ ordinaryMean j ν u∈Set.Icc 0 (j:ℝ) := by
  have bounds (w : (Fin j → ℝ) × ℕ) : ordinaryLoss j u w∈Set.Icc 0 (j:ℝ) := by
    unfold ordinaryLoss; split <;> constructor <;> first | positivity | rfl
  have he : Integrable (ordinaryLoss j u) (clockRowLaw j ν) := (integrable_const (j:ℝ)).mono'
    (ordinary_loss_measurable j u).aestronglyMeasurable (.of_forall fun w => by
      rw [Real.norm_eq_abs,abs_of_nonneg (bounds w).1]; exact (bounds w).2)
  exact ⟨he,integral_nonneg (fun w => (bounds w).1),
    (integral_mono he (integrable_const (j:ℝ)) (fun w => (bounds w).2)).trans_eq (by simp)⟩

/-- The original one-row mean for the centered physical process, evaluated
at its exact exponential clock time. -/
theorem ordinary_mean_at_exposure (j : ℕ) (ν : Measure ℕ) [IsProbabilityMeasure ν] {z : ℝ} (zn : 0≤z) (zl : z<1) :
    ordinaryMean j ν (clockTime z) = ν.real {1}*(1-(1-z)^j)*j := by
  let u := clockTime z
  let D := (firstOrdinaryHit j u) ⁻¹' ({true} : Set Bool)
  have md : MeasurableSet D := (first_ordinary_hit_measurable _ _) (measurableSet_singleton _)
  have eq : ordinaryLoss j u = D.indicator (fun _ => (j:ℝ)) := by
    funext w; cases bit : firstOrdinaryHit j u w <;> simp [ordinaryLoss,D,Set.indicator_apply,bit]
  have prob := ordinary_rank_parameter j ν zn zl
  change ((clockRowLaw j ν).map (firstOrdinaryHit j u)).real {true}=_ at prob
  rw [map_measureReal_apply (first_ordinary_hit_measurable _ _) (measurableSet_singleton _)] at prob
  change (∫ w,ordinaryLoss j u w ∂clockRowLaw j ν)=_
  rw [eq,integral_indicator md,setIntegral_const,smul_eq_mul]
  exact congrArg (fun x : ℝ => x*(j:ℝ)) prob

noncomputable def ordinaryField {n : ℕ} (j : Fin n → ℕ) (S : Finset (Fin n)) (ν : Measure ℕ)
    (u : ℝ) (w : ∀ i,(Fin (j i) → ℝ) × ℕ) :=
  ∑ i,if i∈S then 0 else ordinaryLoss (j i) u (w i)-ordinaryMean (j i) ν u

/-- The physical continuum field is the same random variable as the original
rank CLT, with identical centering, normalization, and exact seed identities. -/
theorem ordinary_height_eq_field {n : ℕ} (j : Fin n → ℕ) (S : Finset (Fin n)) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] {z σ : ℝ} (zn : 0≤z) (zl : z<1) (w : ∀ i,(Fin (j i) → ℝ) × ℕ) :
    ordinaryRankHeight j S (ν.real {1}) z σ w = ordinaryField j S ν (clockTime z) w/σ := by
  classical
  unfold ordinaryRankHeight ordinaryField
  rw [sum_div]
  have idx : univ \ S=univ.filter (fun i => i∉S) := by ext i; simp
  rw [idx,sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases seed : i∈S
  · simp [seed]
  · rw [if_pos seed,if_neg seed,ordinary_mean_at_exposure _ _ zn zl]
    cases bit : firstOrdinaryHit (j i) (clockTime z) (w i) <;> simp [ordinaryLoss,bit]
    ring

/-- Whole-clock centered increments use the same original coordinates as the
ordinary field, including both times at a possible jump. -/
theorem ordinary_field_increment {n : ℕ} (j : Fin n → ℕ) (S : Finset (Fin n)) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] {l r : ℝ} (t : Time l r) (w : ∀ i,(Fin (j i) → ℝ) × ℕ) :
    let P := Measure.pi (fun i => clockRowLaw (j i) ν)
    let X (i : Fin n) (ω : ∀ v,(Fin (j v) → ℝ) × ℕ) (s : Time l r) := if i∈S then 0 else
      ordinaryLoss (j i) s.val (ω i)-ordinaryLoss (j i) l (ω i)
    centered X P w t=ordinaryField j S ν t.val w-ordinaryField j S ν l w := by
  intro P X
  unfold centered ordinaryField
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  by_cases seed : i∈S
  · simp [X,seed]
  · simp only [X,seed,if_false]
    let G y := ordinaryLoss (j i) t.val y-ordinaryLoss (j i) l y
    have meas : Measurable G := (ordinary_loss_measurable (j i) t.val).sub (ordinary_loss_measurable (j i) l)
    have pr := coordinate_law (fun i => clockRowLaw (j i) ν) i
    have roll : (∫ ω,G (ω i) ∂P)=∫ y,G y ∂clockRowLaw (j i) ν := by
      rw [←pr.map_eq,integral_map pr.aemeasurable meas.aestronglyMeasurable]
    change _-(∫ ω,G (ω i) ∂P)=_
    rw [roll,show (∫ y,G y ∂clockRowLaw (j i) ν)=ordinaryMean (j i) ν t.val-ordinaryMean (j i) ν l from
      integral_sub (ordinary_mean_bounds _ _ _).1 (ordinary_mean_bounds _ _ _).1]
    ring

end GTAll.Clocks
