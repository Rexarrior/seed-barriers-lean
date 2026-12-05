import GTAll.PhysicalHistoryTransfer

namespace GTAll.Enumeration
open MeasureTheory Set
set_option autoImplicit false

/-- The slice-wise physical estimate survives mixing over any independent
    initial-data law whenever simplicity has its common fixed matching mass.
    Both events are events on the actual joint data/clock product. -/
theorem conditional_history_mix {L Ω : Type*} [MeasurableSpace L] [MeasurableSpace Ω]
    (μ : Measure L) (P : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
    (A S : Set (L × Ω)) (ma : MeasurableSet A) (ms : MeasurableSet S) {p C : ℝ}
    (mass : ∀ l,P.real {w | (l,w)∈S}=p)
    (bound : ∀ l,|P.real {w | (l,w)∈A ∩ S}/p-P.real {w | (l,w)∈A}|≤C) :
    |(μ.prod P).real (A ∩ S)/(μ.prod P).real S-(μ.prod P).real A|≤C := by
  have slices (B : Set (L × Ω)) (mb : MeasurableSet B) :
      (μ.prod P).real B=∫ l,P.real {w | (l,w)∈B} ∂μ := by
    rw [←integral_indicator_one mb]
    apply (integral_prod (B.indicator (1 : L × Ω → ℝ)) ((integrable_const (μ:=μ.prod P) (1:ℝ)).indicator mb)).trans
    apply integral_congr_ae; apply Filter.Eventually.of_forall; intro l
    exact integral_indicator_one (mb.preimage (measurable_const.prodMk measurable_id : Measurable (fun w : Ω => (l,w))))
  have integr (B : Set (L × Ω)) (mb : MeasurableSet B) :
      Integrable (fun l => P.real {w | (l,w)∈B}) μ := by
    have H := (integrable_const (μ:=μ.prod P) (1:ℝ)).indicator mb
    apply H.integral_prod_left.congr
    apply Filter.Eventually.of_forall; intro l
    exact integral_indicator_one (mb.preimage (measurable_const.prodMk measurable_id : Measurable (fun w : Ω => (l,w))))
  rw [slices _ (ma.inter ms),slices _ ms,slices _ ma]
  simp_rw [mass]
  simp only [integral_const,measureReal_univ_eq_one,one_smul]
  rw [←integral_div,←integral_sub ((integr _ (ma.inter ms)).div_const p) (integr _ ma)]
  calc
    _ ≤ ∫ l,|P.real {w | (l,w)∈A ∩ S}/p-P.real {w | (l,w)∈A}| ∂μ := by
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ:=μ) (fun l => P.real {w | (l,w)∈A ∩ S}/p-P.real {w | (l,w)∈A})
    _ ≤ ∫ _ : L,C ∂μ := integral_mono (((integr _ (ma.inter ms)).div_const p).sub (integr _ ma)).abs (integrable_const _) bound
    _ = C := by simp
end GTAll.Enumeration
