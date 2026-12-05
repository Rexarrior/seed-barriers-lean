import GTAll.ClockEndpoints

namespace GTAll.Endpoints
open Finset MeasureTheory
set_option autoImplicit false
variable {I : Type*} [Fintype I]

/-- One-sided rare-row estimate at fixed exponential tilt. The cost depends on
    the sum of all row probabilities, allowing a deviation much smaller than √n. -/
theorem rare_true (μ : I → Measure Bool) [∀ i,IsProbabilityMeasure (μ i)] (b : ℝ) :
    (Measure.pi μ).real {x | b≤countTrue (fun _ : I => id) x}≤
      Real.exp ((Real.exp 1-1)*(∑ i,(μ i).real {true})-b) := by
  classical
  let W := fun w : I → Bool => ∏ i,(μ i).real {w i}
  let Y := fun w : I → Bool => countTrue (fun _ : I => id) w
  let A := univ.filter (fun w => b≤Y w)
  have atoms (w : I → Bool) : (Measure.pi μ).real {w}=W w := by
    change ((Measure.pi μ) {w}).toReal=_
    rw [←Set.univ_pi_singleton,Measure.pi_pi,ENNReal.toReal_prod]; rfl
  have measureA : (Measure.pi μ).real {w | b≤Y w}=∑ w∈A,W w := by
    rw [show {w | b≤Y w}=(A:Set _) by ext w; simp [A],←sum_measureReal_singleton]
    simp_rw [atoms]
  let f := fun (i : I) (x : Bool) => (μ i).real {x}*Real.exp (if x then 1 else 0)
  have fact (i) : (∑ x,f i x)≤Real.exp ((Real.exp 1-1)*(μ i).real {true}) := by
    have falseMass : (μ i).real {false}=1-(μ i).real {true} := by
      have flip : ({false}:Set Bool)=({true}:Set Bool)ᶜ := by ext b; cases b <;> simp
      rw [flip,measureReal_compl (measurableSet_singleton true),measureReal_univ_eq_one]
    simp [Fintype.sum_bool,f,falseMass]
    linarith only [Real.add_one_le_exp ((Real.exp 1-1)*(μ i).real {true})]
  have mass : (∑ w,W w*Real.exp (Y w))≤Real.exp ((Real.exp 1-1)*(∑ i,(μ i).real {true})) := by
    have prod (w) : W w*Real.exp (Y w)=∏ i,f i (w i) := by
      simp only [f,Y,W,countTrue,id_eq,Real.exp_sum,Finset.prod_mul_distrib]
    simp_rw [prod]; rw [←Fintype.prod_sum f]
    apply (prod_le_prod (fun i _ => sum_nonneg (fun x _ => mul_nonneg measureReal_nonneg (Real.exp_pos _).le)) (fun i _ => fact i)).trans_eq
    rw [←Real.exp_sum,←mul_sum]
  have tail : (∑ w∈A,W w)*Real.exp b≤Real.exp ((Real.exp 1-1)*(∑ i,(μ i).real {true})) := by
    rw [sum_mul]
    exact (sum_le_sum (fun w hw => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mem_filter.mp hw).2)
      (prod_nonneg (fun _ _ => measureReal_nonneg)))).trans
      ((sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => mul_nonneg (prod_nonneg (fun _ _ => measureReal_nonneg)) (Real.exp_pos _).le)).trans mass)
  change (Measure.pi μ).real {w | b≤Y w}≤_
  rw [measureA,Real.exp_sub]
  exact (le_div_iff₀ (Real.exp_pos _)).mpr tail

theorem rare_rows {Ω : I → Type*} [∀ i,MeasurableSpace (Ω i)] (P : (i : I) → Measure (Ω i))
    [∀ i,IsProbabilityMeasure (P i)] (f : (i : I) → Ω i → Bool) (meas : ∀ i,Measurable (f i))
    (b : ℝ) : (Measure.pi P).real {w | b≤countTrue f w}≤
      Real.exp ((Real.exp 1-1)*expectedCount P f-b) := by
  let μ := fun i => (P i).map (f i)
  haveI (i) : IsProbabilityMeasure (μ i) := isProbabilityMeasure_map (meas i).aemeasurable
  have law := measurePreserving_pi P μ (f:=f) (fun i => ⟨meas i,rfl⟩)
  let A := {w : I → Bool | b≤countTrue (fun _ : I => id) w}
  have pre : {w | b≤countTrue f w}=(fun w i => f i (w i)) ⁻¹' A := rfl
  rw [pre]; apply (congrArg ENNReal.toReal (law.measure_preimage A.to_countable.measurableSet.nullMeasurableSet)).le.trans
  have q (i) : (μ i).real {true}=(P i).real {x | f i x=true} := congrArg ENNReal.toReal (Measure.map_apply (meas i) (measurableSet_singleton true))
  simpa only [expectedCount,q] using rare_true μ b

end GTAll.Endpoints
