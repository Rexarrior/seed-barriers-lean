import GTAll.PrescribedWindowPhysicalFieldOrigin

namespace GTAll.Clocks
open MeasureTheory Finset Set Filter Topology GTAll.Path GTAll.ClockMargins

private theorem residual_range_mean (j : ℕ) (ν : Measure ℕ) [IsProbabilityMeasure ν] (u : ℝ) :
    residualMean j ν u∈Icc 0 (j:ℝ) := by
  let h (w : (Fin j → ℝ) × ℕ) := residual_range j w.2 _ (count_le_degree u w.1)
  refine ⟨integral_nonneg (fun w => (h w).1),?_⟩
  apply (integral_mono (physical_residual_integrable j ν u) (integrable_const (j:ℝ)) (fun w => (h w).2)).trans
  simp

/-- A direct maximal probability price for the raw centered residual field,
valid uniformly in the fixed seed identities on the full closed interval. -/
theorem normalized_residual_crossing {n : ℕ} (j : Fin n → ℕ) (S : Finset (Fin n)) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] {d t e : ℝ} (np : 0<n) (dp : 0<d) (cap : ∀ i,(j i:ℝ)≤2*d)
    (tp : 0<t) (small : 16*t≤1/2) (ep : 0<e) :
    let P := Measure.pi (fun i => clockRowLaw (j i) ν)
    let r := clockTime (16*t)
    let σ := d*Real.sqrt (n*t)
    P.real {w | ∃ u∈Icc 0 r,e≤|residualField j S ν u w/σ|}≤32768*(d⁻¹+32*d^2*t)/e^2 := by
  intro P r σ
  let X (i : Fin n) (ω : ∀ v,(Fin (j v) → ℝ) × ℕ) (s : Time 0 r) := if i∈S then 0 else
    residualLoss (j i) s.val (ω i)-residualLoss (j i) 0 (ω i)
  let M w := ⨆ s : Time 0 r,|residualField j S ν s.val w|
  have cost := gaussian_residual_price j S ν np dp cap tp small
  have rn : 0≤r := (clock_inverse (mul_nonneg (by norm_num : (0:ℝ)≤16) tp.le) small (by norm_num)).1
  have orig := residual_clock_loss_supremum j S ν cap dp.le (le_refl 0) rn
  have replace : (fun w => (⨆ s : Time 0 r,|centered X P w s|)^2)=ᵐ[P] fun w => (M w)^2 := by
    filter_upwards [centered_fields_zero j ν] with w good
    congr 1
    apply congrArg iSup
    funext s
    have h := residual_field_increment j S ν s w
    change centered X P w s=residualField j S ν s.val w-residualField j S ν 0 w at h
    rw [h,(good S).2,sub_zero]
  have integr : Integrable (fun w => (M w)^2) P := orig.2.1.congr replace
  have npos : 0<(n:ℝ) := by exact_mod_cast np
  have sp : 0<σ := mul_pos dp (Real.sqrt_pos.mpr (mul_pos npos tp))
  have sq : σ^2=(n:ℝ)*d^2*t := by dsimp [σ]; rw [mul_pow,Real.sq_sqrt (mul_pos npos tp).le]; ring
  let B := {w | (e*σ)^2≤(M w)^2}
  have paid := mul_meas_ge_le_integral_of_nonneg (μ:=P) (f:=fun w => (M w)^2) (.of_forall fun w => sq_nonneg _) integr ((e*σ)^2)
  change (e*σ)^2*P.real B≤_ at paid
  have norm := cost.2
  rw [residual_field_maximum_moment,←sq,div_le_iff₀ (sq_pos_of_pos sp)] at norm
  have bound (w : ∀ i,(Fin (j i) → ℝ) × ℕ) : BddAbove (Set.range (fun s : Time 0 r => |residualField j S ν s.val w|)) := by
    refine ⟨∑ i,(j i:ℝ),?_⟩
    rintro _ ⟨s,rfl⟩
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i _
    by_cases hi : i∈S
    · simp [hi]
    · simp only [hi,if_false]
      have low := residual_range (j i) (w i).2 _ (count_le_degree s.val (w i).1)
      change residualLoss (j i) s.val (w i)∈Icc 0 (j i:ℝ) at low
      have av := residual_range_mean (j i) ν s.val
      exact abs_le.mpr ⟨by linarith only [low.1,av.2],by linarith only [low.2,av.1]⟩
  have incl : {w | ∃ u∈Icc 0 r,e≤|residualField j S ν u w/σ|}⊆B := by
    rintro w ⟨u,mem,large⟩
    rw [abs_div,abs_of_pos sp,le_div_iff₀ sp] at large
    exact pow_le_pow_left₀ (mul_pos ep sp).le (large.trans (le_ciSup (bound w) (⟨u,mem⟩ : Time 0 r))) 2
  apply (measureReal_mono (μ:=P) incl).trans
  apply (le_div_iff₀ (sq_pos_of_pos ep)).mpr
  apply (le_of_mul_le_mul_right _ (sq_pos_of_pos sp))
  have lifted := paid.trans norm
  rw [mul_pow] at lifted
  linarith only [lifted]

end GTAll.Clocks
