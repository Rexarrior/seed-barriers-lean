import GTAll.PrescribedWindowCenteredOrdinary
import GTAll.PrescribedWindowResidualPath
import GTAll.SeedProfile
import GTAll.ClockDistinct

namespace GTAll.Clocks
open MeasureTheory Finset Filter GTAll.Path

noncomputable def residualMean (j : ℕ) (ν : Measure ℕ) (u : ℝ) := ∫ w,residualLoss j u w ∂clockRowLaw j ν
noncomputable def residualField {n : ℕ} (j : Fin n → ℕ) (S : Finset (Fin n)) (ν : Measure ℕ)
    (u : ℝ) (w : ∀ i,(Fin (j i) → ℝ) × ℕ) :=
  ∑ i,if i∈S then 0 else residualLoss (j i) u (w i)-residualMean (j i) ν u

theorem physical_residual_integrable (j : ℕ) (ν : Measure ℕ) [IsProbabilityMeasure ν] (u : ℝ) :
    Integrable (residualLoss j u) (clockRowLaw j ν) := by
  apply (integrable_const (μ:=clockRowLaw j ν) (j:ℝ)).mono' (residual_loss_measurable j u).aestronglyMeasurable
  apply Eventually.of_forall
  intro w
  have b := residual_range j w.2 _ (count_le_degree u w.1)
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤residualLoss j u w from b.1)]
  exact b.2

private theorem positive_row_mark (j : ℕ) (ν : Measure ℕ) [IsProbabilityMeasure ν] (pos : ν.real {0}=0) :
    ∀ᵐ w ∂clockRowLaw j ν,0<w.2 := by
  have labels : ∀ᵐ R ∂ν,0<R := by
    rw [ae_iff]; change ν {R | ¬0<R}=0
    rw [show {R : ℕ | ¬0<R}={0} by ext R; simp]
    exact ((ENNReal.toReal_eq_zero_iff _).mp pos).resolve_right (measure_ne_top _ _)
  exact (Measure.quasiMeasurePreserving_snd (μ:=Measure.pi (fun _ : Fin j => lifetime)) (ν:=ν)).tendsto_ae labels

/-- Complementarity of the three row means, including all marks greater than the degree. -/
theorem physical_row_mean_split (j : ℕ) (ν : Measure ℕ) [IsProbabilityMeasure ν] (pos : ν.real {0}=0) (u : ℝ) :
    (∫ w,inactiveEnds j u w ∂clockRowLaw j ν)+ordinaryMean j ν u+residualMean j ν u=j := by
  let P := clockRowLaw j ν
  have both : Integrable (fun w => inactiveEnds j u w+ordinaryLoss j u w) P :=
    (inactive_integrable j u ν).add (ordinary_mean_bounds j ν u).1
  unfold ordinaryMean residualMean
  rw [←integral_add (inactive_integrable j u ν) (ordinary_mean_bounds j ν u).1,
      ←integral_add both (physical_residual_integrable j ν u)]
  have point : (fun w => inactiveEnds j u w+ordinaryLoss j u w+residualLoss j u w) =ᵐ[P] fun _ => (j:ℝ) := by
    filter_upwards [positive_row_mark j ν pos] with w hw
    linarith only [loss_decomposition j u w hw]
  rw [integral_congr_ae point,integral_const]; simp

/-- At every time on one probability-one original row sample, the centered
latent height equals the ordinary process plus the residual process and the
signed seed-composition term. -/
theorem physical_latent_height_decomposition {n : ℕ} (j : Fin n → ℕ) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (pos : ν.real {0}=0) :
    ∀ᵐ w ∂Measure.pi (fun i => clockRowLaw (j i) ν),∀ (S : Finset (Fin n)) (u F : ℝ),
      F-(∑ i,nonseedRow j S u i (w i)) =
      (F-meanProfile j (fun _ => ν) S.card u)+ordinaryField j S ν u w+residualField j S ν u w-
        (inactiveProfile j (fun _ => ν) S u-meanProfile j (fun _ => ν) S.card u) := by
  have marks : ∀ᵐ w ∂Measure.pi (fun i => clockRowLaw (j i) ν),∀ i,0<(w i).2 := ae_all_iff.mpr (fun i =>
    (coordinate_law (fun i => clockRowLaw (j i) ν) i).quasiMeasurePreserving.tendsto_ae (positive_row_mark _ ν pos))
  filter_upwards [marks] with w mark
  intro S u F
  have eq : (∑ i,nonseedRow j S u i (w i))+ordinaryField j S ν u w+residualField j S ν u w =
      inactiveProfile j (fun _ => ν) S u := by
    unfold ordinaryField residualField inactiveProfile
    rw [←sum_add_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases s : i∈S
    · simp [nonseedRow,s]
    · simp only [nonseedRow,s,if_false]
      linarith only [physical_row_mean_split (j i) ν pos u,loss_decomposition (j i) u (w i) (mark i)]
  linarith only [eq]

end GTAll.Clocks
