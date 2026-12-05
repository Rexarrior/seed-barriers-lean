import GTAll.GapExpectation
import GTAll.RaceOutput

namespace GTAll.Clocks

open MeasureTheory ProbabilityTheory Set intervalIntegral
open scoped ENNReal

noncomputable def tiltPrimitive (f : ℝ → ℝ) (t : ℝ) := ∫ s in (0:ℝ)..t,Real.exp (f s)-1
noncomputable def quietFactor (f : ℝ → ℝ) (rate t h : ℝ) :=
  Real.exp (-rate*(tiltPrimitive f (t+h)-tiltPrimitive f t))
noncomputable def ringFactor (f : ℝ → ℝ) (rate t h : ℝ) := Real.exp (f (t+h))*quietFactor f rate t h

theorem primitive_continuous {f : ℝ → ℝ} (hf : Continuous f) : Continuous (tiltPrimitive f) := by
  have cf := (Real.continuous_exp.comp hf).sub (continuous_const (y:=(1:ℝ)))
  apply continuous_iff_continuousAt.mpr
  intro x; exact (integral_hasDerivAt_right (cf.intervalIntegrable 0 x)
    cf.aestronglyMeasurable.stronglyMeasurableAtFilter cf.continuousAt).continuousAt

theorem gap_factors_continuous {f : ℝ → ℝ} (hf : Continuous f) (rate : ℝ) :
    Continuous (fun p : ℝ × ℝ => quietFactor f rate p.1 p.2) ∧
    Continuous (fun p : ℝ × ℝ => ringFactor f rate p.1 p.2) := by
  have base := primitive_continuous hf
  have shift := continuous_fst.add (continuous_snd : Continuous (Prod.snd : ℝ × ℝ → ℝ))
  have cq : Continuous (fun p : ℝ × ℝ => quietFactor f rate p.1 p.2) :=
    Real.continuous_exp.comp (continuous_const.mul ((base.comp shift).sub (base.comp continuous_fst)))
  exact ⟨cq,(Real.continuous_exp.comp (hf.comp shift)).mul cq⟩

theorem shifted_primitive {f : ℝ → ℝ} (hf : Continuous f) (t s : ℝ) :
    (∫ x in (0:ℝ)..s,Real.exp (f (t+x))-1)=tiltPrimitive f (t+s)-tiltPrimitive f t := by
  let F := fun x => Real.exp (f x)-1
  have cf : Continuous F := (Real.continuous_exp.comp hf).sub continuous_const
  have sh := integral_comp_add_left (a:=0) (b:=s) F t
  simp only [add_zero] at sh
  change (∫ x in (0:ℝ)..s,F (t+x))=(∫ x in (0:ℝ)..(t+s),F x)-(∫ x in (0:ℝ)..t,F x)
  rw [sh,←integral_add_adjacent_intervals (cf.intervalIntegrable 0 t) (cf.intervalIntegrable t (t+s))]; ring

theorem gap_positive (m : ℕ) : ∀ᵐ s ∂gapLaw m,0<s := by
  rw [ae_iff]; simp only [not_lt]
  change gapLaw m (Iic 0)=0
  exact (measureReal_eq_zero_iff).mp (by
    rw [←cdf_eq_real]
    simpa [gapLaw,exponentialCDFReal] using exponentialCDFReal_eq (r:=(m:ℝ)+1) (by positivity) 0)

private theorem shifted_mean (m : ℕ) {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) {h : ℝ} (hh : 0≤h) :
    (∫ s in Ioc 0 h,ringFactor f ((m:ℝ)+1) t s ∂gapLaw m)+(gapLaw m).real (Ioi h)*quietFactor f ((m:ℝ)+1) t h=1 := by
  let rate := (m:ℝ)+1
  have hr : 0<rate := by dsimp [rate]; positivity
  have actual := gap_expectation hr hh (fun s => f (t+s)) (hf.comp (continuous_const.add continuous_id))
  dsimp only at actual
  simp_rw [shifted_primitive hf] at actual
  exact actual

private theorem factor_integrable (m : ℕ) {f : ℝ → ℝ} (hf : Continuous f) (t h : ℝ) :
    IntegrableOn (ringFactor f ((m:ℝ)+1) t) (Ioc 0 h) (gapLaw m) := by
  have cp := primitive_continuous hf
  have cr : Continuous (ringFactor f ((m:ℝ)+1) t) := by
    unfold ringFactor quietFactor
    fun_prop
  exact (cr.continuousOn.integrableOn_Icc (μ:=gapLaw m)).mono_set Ioc_subset_Icc_self

private theorem quiet_measure (m : ℕ) (h : ℝ) : gapLaw m ((Ioc 0 h)ᶜ)=ENNReal.ofReal ((gapLaw m).real (Ioi h)) := by
  have same : ((Ioc 0 h)ᶜ : Set ℝ)=ᵐ[gapLaw m] Ioi h := by
    filter_upwards [gap_positive m] with s hs
    apply propext
    change (¬(0<s ∧ s≤h)) ↔ h<s
    simp [hs]
  exact (measure_congr same).trans (ofReal_measureReal (μ:=gapLaw m) (s:=Ioi h)).symm

/-- Exact likelihood for a one-ring or deadline decision at physical time t. -/
theorem gap_bet_mean (m : ℕ) {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) {h : ℝ} (hh : 0≤h) :
    let rate := (m:ℝ)+1
    (∫⁻ s in Ioc 0 h,ENNReal.ofReal (ringFactor f rate t s) ∂gapLaw m)+
      gapLaw m ((Ioc 0 h)ᶜ)*ENNReal.ofReal (quietFactor f rate t h)=1 := by
  let rate := (m:ℝ)+1
  have non (s : ℝ) : 0≤ringFactor f rate t s := mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have conv := ofReal_integral_eq_lintegral_ofReal (factor_integrable m hf t h) (Filter.Eventually.of_forall non)
  have hq : 0≤quietFactor f rate t h := (Real.exp_pos _).le
  have actual := congrArg ENNReal.ofReal (shifted_mean m hf t hh)
  dsimp only
  rw [←conv,quiet_measure,←ENNReal.ofReal_mul measureReal_nonneg]
  exact (ENNReal.ofReal_add (integral_nonneg non) (mul_nonneg measureReal_nonneg hq)).symm.trans (actual.trans ENNReal.ofReal_one)

end GTAll.Clocks
