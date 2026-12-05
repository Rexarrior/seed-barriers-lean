import GTAll.PrescribedWindowHeightDecomposition
import GTAll.PrescribedWindowGaussianRemainder

namespace GTAll.Clocks
open MeasureTheory Finset Filter GTAll.Path

/-- At the physical origin all original clocks are positive. This eliminates
both random row losses even for arbitrary thresholds, including zero. -/
theorem row_losses_zero (j : ℕ) (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    ∀ᵐ w ∂clockRowLaw j ν,ordinaryLoss j 0 w=0 ∧ residualLoss j 0 w=0 := by
  have pos := (Measure.quasiMeasurePreserving_fst (μ:=Measure.pi (fun _ : Fin j => lifetime)) (ν:=ν)).tendsto_ae
    (clocks_positive j)
  filter_upwards [pos] with w hw
  have empty : ringCount 0 w.1=0 := by
    simp [ringCount,expired,fun i => not_le.mpr (hw i)]
  have resid : residualAt j w.2 0=0 := by
    by_cases h : 2≤w.2
    · simp [residualAt,h,show ¬ w.2≤0 by omega]
    · simp [residualAt,h]
  simp [ordinaryLoss,firstOrdinaryHit,residualLoss,empty,resid]

/-- Simultaneous for every choice of seed identities on a single original
row array, including the empty set. -/
theorem centered_fields_zero {n : ℕ} (j : Fin n → ℕ) (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    ∀ᵐ w ∂Measure.pi (fun i => clockRowLaw (j i) ν),∀ S,
      ordinaryField j S ν 0 w=0 ∧ residualField j S ν 0 w=0 := by
  have means (i : Fin n) : ordinaryMean (j i) ν 0=0 ∧ residualMean (j i) ν 0=0 := by
    constructor
    · exact (integral_congr_ae ((row_losses_zero (j i) ν).mono fun _ h => h.1)).trans (integral_zero _ _)
    · exact (integral_congr_ae ((row_losses_zero (j i) ν).mono fun _ h => h.2)).trans (integral_zero _ _)
  have rows := ae_all_iff.mpr (fun i => (coordinate_law (fun i => clockRowLaw (j i) ν) i).quasiMeasurePreserving.tendsto_ae
    (row_losses_zero (j i) ν))
  filter_upwards [rows] with w hw
  intro S
  simp [ordinaryField,residualField,fun i => (hw i).1,fun i => (hw i).2,fun i => (means i).1,fun i => (means i).2]

theorem residual_field_increment {n : ℕ} (j : Fin n → ℕ) (S : Finset (Fin n)) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] {l r : ℝ} (t : Time l r) (w : ∀ i,(Fin (j i) → ℝ) × ℕ) :
    let P := Measure.pi (fun i => clockRowLaw (j i) ν)
    let X (i : Fin n) (ω : ∀ v,(Fin (j v) → ℝ) × ℕ) (s : Time l r) := if i∈S then 0 else
      residualLoss (j i) s.val (ω i)-residualLoss (j i) l (ω i)
    centered X P w t=residualField j S ν t.val w-residualField j S ν l w := by
  intro P X
  unfold centered residualField
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  by_cases seed : i∈S
  · simp [X,seed]
  · simp only [X,seed,if_false]
    let G y := residualLoss (j i) t.val y-residualLoss (j i) l y
    have meas : Measurable G := (residual_loss_measurable (j i) t.val).sub (residual_loss_measurable (j i) l)
    have pr := coordinate_law (fun i => clockRowLaw (j i) ν) i
    have roll : (∫ ω,G (ω i) ∂P)=∫ y,G y ∂clockRowLaw (j i) ν := by
      rw [←pr.map_eq,integral_map pr.aemeasurable meas.aestronglyMeasurable]
    change _-(∫ ω,G (ω i) ∂P)=_
    rw [roll,show (∫ y,G y ∂clockRowLaw (j i) ν)=residualMean (j i) ν t.val-residualMean (j i) ν l from
      integral_sub (physical_residual_integrable _ _ _) (physical_residual_integrable _ _ _)]
    ring


/-- The cost used in the continuum error estimate is the second moment
of the original centered residual field itself, with the whole clock path. -/
theorem residual_field_maximum_moment {n : ℕ} (j : Fin n → ℕ) (S : Finset (Fin n))
    (ν : Measure ℕ) [IsProbabilityMeasure ν] (u : ℝ) :
    physicalResidualMaximumMoment j S ν u =
      ∫ w,(⨆ s : Time 0 u,|residualField j S ν s.val w|)^2 ∂Measure.pi (fun i => clockRowLaw (j i) ν) := by
  apply integral_congr_ae
  filter_upwards [centered_fields_zero j ν] with w hw
  congr 1
  apply congrArg iSup
  funext s
  simp only [residual_field_increment j S ν s w,(hw S).2,sub_zero]

end GTAll.Clocks
