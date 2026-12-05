import GTAll.AnnealedMarkStripBudget

namespace GTAll.ERCenter
open GTAll.Marks GTAll.HitTimes GTAll.Rows Finset MeasureTheory Filter

/-- The physical early maximal inequality in the normalization relevant to
the annealed Gaussian window. There is no logarithmic loss at this step. -/
theorem original_early_noise_price (c q L : ℝ) (cp : 0<c) (qp : 0<q) (large : 1+16*c/q<L) :
    ∀ᶠ d : ℝ in atTop,∀ n : ℕ,d^5≤n →
    ∀ (ν : Measure ℕ) (μ : Measure Bool) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ],
    ν.real {0}=0 → ν.real {1}=(1-c/d)/d → q≤ν.real {2} → μ.real {true}=d/n →
    ∀ S : Finset (Fin n),∀ e : ℝ,0<e →
    let H := cutoff L n d
    let P := (Measure.pi (fun _ : Fin n => ν)).prod (innovationLaw n (Fin n) μ)
    P.real {w | ∃ t≤H,e< |centeredCount S ν μ t w|}≤16*(1+4*L)*H/e^2 := by
  filter_upwards [early_crossing_increment c q L cp qp large] with d inc
  intro n n5 ν μ _ _ zero first two rate S e ep H P
  have law := (threshold_law_of_atoms ν zero first two).1
  have price := inc n n5 _ law 0 H (by simp [H])
  have eq : erParameter ν μ H=bin (d/n) H (thresholdCDF ν) := by
    rw [←rate,←threshold_crossing_real]; exact congrArg ENNReal.toReal (threshold_binomial_parameter H ν μ).symm
  simp only [Nat.zero_add,bin,law.zero,sub_zero] at price
  have a := (finite_physical_maximum (n:=n) S ν μ H ep).1
  rw [Fintype.card_fin,eq] at a
  apply a.trans (div_le_div_of_nonneg_right _ (sq_nonneg _))
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left price (by norm_num : (0:ℝ)≤16)

end GTAll.ERCenter
