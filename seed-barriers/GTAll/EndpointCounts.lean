import GTAll.IndicatorTail

set_option autoImplicit false

namespace GTAll.Endpoints
open Finset MeasureTheory Set

variable {I : Type*} [Fintype I] [Nonempty I] {Ω : I → Type*} [∀ i,MeasurableSpace (Ω i)]

noncomputable def countTrue (f : (i : I) → Ω i → Bool) (w : ∀ i,Ω i) : ℝ :=
  ∑ i,if f i (w i) then (1:ℝ) else 0
noncomputable def expectedCount (P : (i : I) → Measure (Ω i)) (f : (i : I) → Ω i → Bool) : ℝ :=
  ∑ i,(P i).real {x | f i x=true}

/-- Each one-sided endpoint count has the sharp cost exp(-2e²/n), even
    for different row laws. The two counts may depend on the very same rows. -/
theorem endpoint_upper (P : (i : I) → Measure (Ω i)) [∀ i,IsProbabilityMeasure (P i)]
    (f : (i : I) → Ω i → Bool) (mf : ∀ i,Measurable (f i)) {e : ℝ} (ep : 0<e) :
    (Measure.pi P).real {w | e≤countTrue f w-expectedCount P f}≤Real.exp (-2*e^2/(Fintype.card I:ℝ)) := by
  classical
  let B := fun i => (P i).map (f i)
  haveI (i) : IsProbabilityMeasure (B i) := isProbabilityMeasure_map (mf i).aemeasurable
  have law := measurePreserving_pi P B (f:=f) (fun i => ⟨mf i,rfl⟩)
  let A := {x : I → Bool | e≤∑ i,boolScore ((B i).real {true}) (x i)}
  have mA : MeasurableSet A := A.to_countable.measurableSet
  have q (i) : (B i).real {true}=(P i).real {x | f i x=true} := congrArg ENNReal.toReal (Measure.map_apply (mf i) (measurableSet_singleton true))
  have pre : {w | e≤countTrue f w-expectedCount P f}=(fun w i => f i (w i)) ⁻¹' A := by
    ext w; simp [A,countTrue,expectedCount,boolScore,Finset.sum_sub_distrib,q]
  rw [pre]
  exact (congrArg ENNReal.toReal (law.measure_preimage mA.nullMeasurableSet)).le.trans (indicator_upper B ep)

omit [Nonempty I] in
theorem count_complements (P : (i : I) → Measure (Ω i)) [∀ i,IsProbabilityMeasure (P i)]
    (f : (i : I) → Ω i → Bool) (mf : ∀ i,Measurable (f i)) (w : ∀ i,Ω i) :
    countTrue (fun i x => !(f i x)) w-expectedCount P (fun i x => !(f i x))=
      expectedCount P f-countTrue f w := by
  classical
  have qb (i) : (P i).real {x | (!(f i x))=true}=1-(P i).real {x | f i x=true} := by
    have id : {x | (!(f i x))=true}={x | f i x=true}ᶜ := by ext x; cases f i x <;> simp
    have meas : MeasurableSet {x | f i x=true} := (mf i) (measurableSet_singleton true)
    rw [id,measureReal_compl meas,measureReal_univ_eq_one]
  have inv (i) : (if !(f i (w i)) then (1:ℝ) else 0)=1-(if f i (w i) then (1:ℝ) else 0) := by cases f i (w i) <;> norm_num
  simp only [countTrue,expectedCount,qb,inv,Finset.sum_sub_distrib]; ring

theorem endpoint_pair (P : (i : I) → Measure (Ω i)) [∀ i,IsProbabilityMeasure (P i)]
    (fail twos : (i : I) → Ω i → Bool) (mf : ∀ i,Measurable (fail i)) (mt : ∀ i,Measurable (twos i))
    {e : ℝ} (ep : 0<e) :
    (Measure.pi P).real {w | countTrue fail w>expectedCount P fail+e ∨ countTrue twos w<expectedCount P twos-e}≤
      2*Real.exp (-2*e^2/(Fintype.card I:ℝ)) := by
  let neg := fun i x => !(twos i x)
  have mn (i) : Measurable (neg i) := (measurable_of_finite (fun b : Bool => !b)).comp (mt i)
  have inc : {w | countTrue fail w>expectedCount P fail+e ∨ countTrue twos w<expectedCount P twos-e}⊆
      {w | e≤countTrue fail w-expectedCount P fail} ∪ {w | e≤countTrue neg w-expectedCount P neg} := by
    intro w bad
    rcases bad with q|q
    · exact Or.inl (by change e≤countTrue fail w-expectedCount P fail; linarith)
    · right; change e≤countTrue neg w-expectedCount P neg; rw [count_complements P twos mt w]; linarith
  exact (measureReal_mono inc).trans ((measureReal_union_le _ _).trans
    ((add_le_add (endpoint_upper P fail mf ep) (endpoint_upper P neg mn ep)).trans_eq (by ring)))

end GTAll.Endpoints
