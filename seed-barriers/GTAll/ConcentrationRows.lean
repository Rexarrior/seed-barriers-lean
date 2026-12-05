import GTAll.ClockContinuity
import GTAll.BernsteinAbsolute

namespace GTAll.Clocks

open MeasureTheory ProbabilityTheory Finset

theorem inactive_measurable (j : ℕ) (u : ℝ) : Measurable (inactiveEnds j u) := by
  have hm : Measurable (fun w : (Fin j → ℝ) × ℕ => ringCount u w.1) := (measurable_ring j u).comp (measurable_fst (β:=ℕ))
  exact (measurable_const.sub ((measurable_of_countable (fun k : ℕ => (k:ℝ))).comp hm)).ite
    (measurableSet_lt hm measurable_snd) measurable_const

noncomputable def varianceTerm (j : ℕ) (ν : Measure ℕ) (z : ℝ) : ℝ :=
  ν.real {1}*j^3*z+j*z+j^4*z^2/2

noncomputable def varianceBudget {I : Type*} [Fintype I] (d : I → ℕ)
    (ν : I → Measure ℕ) (D z : ℝ) : ℝ :=
  min (Fintype.card I*D^2) (∑ i,varianceTerm (d i) (ν i) z)

theorem varianceTerm_mono (j : ℕ) (ν : Measure ℕ) {u r : ℝ} (hu : 0≤u) (hr : u≤r) :
    varianceTerm j ν (hitProb u)≤varianceTerm j ν (hitProb r) := by
  have h : hitProb u≤hitProb r := sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg hr)) 1
  have z : 0≤hitProb u := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu))
  unfold varianceTerm
  gcongr

section
variable {I : Type*} [Fintype I] [DecidableEq I] (d : I → ℕ) (ν : I → Measure ℕ)
variable [∀ i,IsProbabilityMeasure (ν i)]

noncomputable def nonseedRow (S : Finset I) (u : ℝ) (i : I) (w : (Fin (d i) → ℝ) × ℕ) : ℝ :=
  if i∈S then 0 else inactiveEnds (d i) u w

omit [Fintype I] in
private theorem masked_row (S : Finset I) (u : ℝ) (i : I) :
    nonseedRow d S u i = if i∈S then (fun _ => 0) else inactiveEnds (d i) u := by
  funext w; by_cases h : i∈S <;> simp [nonseedRow,h]

theorem nonseed_variance (S : Finset I) {u r D : ℝ} (hu : 0≤u) (hr : u≤r)
    (degree : ∀ i,(d i : ℝ)≤D) (positive : ∀ i,∀ᵐ k ∂ν i,0<k) :
    ∑ i,variance (nonseedRow d S u i) (clockRowLaw (d i) (ν i))≤varianceBudget d ν D (hitProb r) := by
  have row (i : I) : variance (nonseedRow d S u i) (clockRowLaw (d i) (ν i))≤
      min (D^2) (varianceTerm (d i) (ν i) (hitProb r)) := by
    by_cases h : i∈S
    · have z : 0≤hitProb r := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hu.trans hr)))
      rw [masked_row,if_pos h,variance_eq_integral measurable_const.aemeasurable]; simp only [integral_zero,sub_zero,zero_pow (by decide : 2≠0)]
      apply le_min (sq_nonneg D)
      unfold varianceTerm; positivity
    · rw [masked_row,if_neg h]
      apply (inactive_variance _ hu _ (positive i)).trans
      exact min_le_min (by gcongr; exact degree i) (varianceTerm_mono _ _ hu hr)
  apply le_min
  · simpa using sum_le_sum (s:=univ) (fun i _ => (row i).trans (min_le_left _ _))
  · exact sum_le_sum (fun i _ => (row i).trans (min_le_right _ _))

noncomputable def rowDeviation (S : Finset I) (u : ℝ) (w : ∀ i,(Fin (d i) → ℝ) × ℕ) : ℝ :=
  (∑ i,nonseedRow d S u i (w i))-(∑ i,∫ x,nonseedRow d S u i x ∂clockRowLaw (d i) (ν i))

/-- Conditional on each deterministic seed set, on the original product of heterogeneous
    clocks and thresholds. The budget uses the right endpoint even if the test time is earlier. -/
theorem fixed_seed_bernstein (S : Finset I) {u r D e : ℝ} (hu : 0≤u) (hr : u≤r)
    (hD : 0<D) (he : 0<e) (degree : ∀ i,(d i : ℝ)≤D) (positive : ∀ i,∀ᵐ k ∂ν i,0<k) :
    (Measure.pi (fun i => clockRowLaw (d i) (ν i))).real {w | e≤|rowDeviation d ν S u w|}≤
      2*Real.exp (-(e^2)/(2*(varianceBudget d ν D (hitProb r)+D*e/3))) := by
  have vb := nonseed_variance d ν S hu hr degree positive
  apply GTAll.Concentration.centered_product_bernstein _ (nonseedRow d S u) _ hD
    ((sum_nonneg (fun i _ => variance_nonneg _ _)).trans vb) he _ vb
  · intro i; rw [masked_row]; split_ifs
    · exact measurable_const
    · exact inactive_measurable _ _
  · intro i x; by_cases h : i∈S <;> simp only [nonseedRow,h,if_true,if_false]
    · exact ⟨le_rfl,hD.le⟩
    · exact ⟨(inactive_range _ _ x).1,(inactive_range _ _ x).2.trans (degree i)⟩

theorem fixed_seed_grid_bernstein (S : Finset I) {N : ℕ} (time : Fin N → ℝ) {r D e : ℝ}
    (grid : ∀ k,time k∈Set.Icc 0 r) (hD : 0<D) (he : 0<e) (degree : ∀ i,(d i : ℝ)≤D)
    (positive : ∀ i,∀ᵐ k ∂ν i,0<k) :
    (Measure.pi (fun i => clockRowLaw (d i) (ν i))).real (⋃ k,{w | e≤|rowDeviation d ν S (time k) w|})≤
      2*N*Real.exp (-(e^2)/(2*(varianceBudget d ν D (hitProb r)+D*e/3))) := by
  apply (measureReal_iUnion_fintype_le _).trans
  apply (sum_le_sum (s:=univ) (fun k _ => fixed_seed_bernstein d ν S (grid k).1 (grid k).2 hD he degree positive)).trans
  simp; ring_nf; exact le_rfl

end
end GTAll.Clocks
