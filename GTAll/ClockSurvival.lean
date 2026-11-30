import GTAll.ClockDistinct

namespace GTAll.Clocks

open MeasureTheory ProbabilityTheory Set Finset

theorem survival {u : ℝ} (hu : 0≤u) : lifetime.real (Ioi u)=Real.exp (-u) := by
  rw [←compl_Iic,measureReal_compl measurableSet_Iic,←cdf_eq_real]
  have h := exponentialCDFReal_eq (r:=1) zero_lt_one u
  rw [measureReal_univ_eq_one]
  change 1-exponentialCDFReal 1 u=_
  simp [hu] at h
  linarith

theorem clock_tail {u : ℝ} (hu : 0≤u) : lifetime (Ioi u)=ENNReal.ofReal (Real.exp (-u)) := by
  rw [←ofReal_measureReal,survival hu]

/-- Whole residual measure of a single end conditional on survival to u;
    written without division by any conditioning density. -/
theorem residual_measure {u : ℝ} (hu : 0≤u) :
    (lifetime.restrict (Ioi u)).map (fun x => x-u)=ENNReal.ofReal (Real.exp (-u)) • lifetime := by
  have m : Measurable (fun x : ℝ => x-u) := measurable_id.sub measurable_const
  apply Measure.ext_of_Iic
  intro t
  rw [Measure.map_apply m measurableSet_Iic,Measure.restrict_apply (m measurableSet_Iic),
    Measure.smul_apply,smul_eq_mul]
  have pre : (fun x : ℝ => x-u) ⁻¹' Iic t=Iic (u+t) := by ext x; simp; constructor <;> intro h <;> linarith
  rw [pre]
  by_cases ht : 0≤t
  · have eq : Iic (u+t) ∩ Ioi u=Ioi u \ Ioi (u+t) := by ext x; simp [and_comm]
    apply (ENNReal.toReal_eq_toReal (measure_ne_top _ _) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))).mp
    rw [eq]
    change lifetime.real (Ioi u \ Ioi (u+t))=_
    rw [measureReal_diff (μ:=lifetime) (Set.Ioi_subset_Ioi (show u≤u+t by linarith)) measurableSet_Ioi,survival hu,survival (add_nonneg hu ht),
      ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_pos _).le]
    have cdf := exponentialCDFReal_eq (r:=1) zero_lt_one t
    have F : lifetime.real (Iic t)=1-Real.exp (-t) := by
      rw [←cdf_eq_real]; simpa [lifetime,exponentialCDFReal,ht] using cdf
    change _=Real.exp (-u)*lifetime.real (Iic t)
    rw [F,neg_add,Real.exp_add]; ring
  · have empty : Iic (u+t) ∩ Ioi u=∅ := by
      ext x; simp only [Set.mem_inter_iff,Set.mem_Iic,Set.mem_Ioi,Set.mem_empty_iff_false,iff_false]
      rintro ⟨h,k⟩; linarith
    rw [empty,measure_empty]
    have zero : lifetime (Iic t)=0 := (measureReal_eq_zero_iff).mp (by
      rw [←cdf_eq_real]; simpa [lifetime,exponentialCDFReal,ht] using exponentialCDFReal_eq (r:=1) zero_lt_one t)
    rw [zero,mul_zero]

/-- Deterministic-time memorylessness jointly for every still unexpired end.
    All measurable observations of the residual vector see the original product law. -/
theorem residual_array (n : ℕ) {u : ℝ} (hu : 0≤u) :
    let P := Measure.pi (fun _ : Fin n => lifetime)
    let alive := Set.univ.pi (fun _ : Fin n => Ioi u)
    (P.restrict alive).map (fun x i => x i-u)=(ENNReal.ofReal (Real.exp (-u)))^n • P := by
  dsimp only
  let c := ENNReal.ofReal (Real.exp (-u))
  have m : Measurable (fun x : Fin n → ℝ => fun i => x i-u) :=
    measurable_pi_lambda _ (fun i => (measurable_pi_apply i).sub measurable_const)
  rw [Measure.restrict_pi_pi]
  haveI : IsFiniteMeasure (c • lifetime) := ⟨by simp [c,Measure.smul_apply]⟩
  have mp := measurePreserving_pi (fun _ : Fin n => lifetime.restrict (Ioi u))
    (fun _ : Fin n => c • lifetime) (f:=fun _ x => x-u)
    (fun _ => ⟨measurable_id.sub measurable_const,residual_measure hu⟩)
  rw [mp.map_eq]
  apply Measure.pi_eq
  intro s hs
  rw [Measure.smul_apply,Measure.pi_pi]
  simp [Measure.smul_apply,smul_eq_mul,Finset.prod_mul_distrib,c]

end GTAll.Clocks
