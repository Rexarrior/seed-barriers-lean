import GTAll.DeadlineJointTiming

namespace GTAll.Service
open MeasureTheory Set
open scoped ENNReal

/-- For a measurable original failure event one may bound its discrete
slices at fixed delays and its clock exceptions under the joint law.
Only the observable failure has to be measurable. -/
theorem joint_failure_from_slices {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure X) (Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (D E : Set (X × Y)) (md : MeasurableSet D) (G : Y → Set X) {δ : ℝ} (nn : 0≤δ)
    (pay : ∀ᵐ y ∂Q,P.real (G y)≤δ)
    (outside : ∀ᵐ y ∂Q,∀ x,(x,y)∈D → (x,y)∉E → x∈G y) :
    (P.prod Q).real D≤δ+(P.prod Q).real E := by
  let M := P.prod Q
  let T := toMeasurable M E
  have mt : MeasurableSet T := measurableSet_toMeasurable M E
  have bounds : ∀ᵐ y ∂Q,P ((fun x => (x,y)) ⁻¹' (D \ T))≤ENNReal.ofReal δ := by
    filter_upwards [pay,outside] with y budget inclusion
    apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) nn).mpr
    exact (measureReal_mono (μ:=P) (fun x hx => inclusion x hx.1 (fun h => hx.2 (subset_toMeasurable M E h)))).trans budget
  have cost : M.real (D \ T)≤δ := by
    apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) nn).mp
    change (P.prod Q) (D \ T)≤_
    rw [Measure.prod_apply_symm (md.diff mt)]
    exact (lintegral_mono_ae bounds).trans_eq (by simp)
  have parts : D⊆(D \ T)∪T := fun x hx => by
    by_cases h : x∈T
    · exact Or.inr h
    · exact Or.inl ⟨hx,h⟩
  have eq : M.real T=M.real E := congrArg ENNReal.toReal (measure_toMeasurable E)
  exact (measureReal_mono (μ:=M) parts).trans ((measureReal_union_le _ _).trans (add_le_add cost eq.le))

end GTAll.Service
