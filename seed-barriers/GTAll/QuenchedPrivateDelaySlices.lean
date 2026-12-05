import GTAll.OriginalFrozenEnergyBound
namespace GTAll.Service
open MeasureTheory Finset

/-- Average a masked cap event over private seeds and edge words at a
fixed numerical delay, then integrate the delay. A per-seed bound on
the joint edge/delay law suffices. -/
theorem private_delay_cap_slices {S B Ω : Type*} [Fintype S]
    [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace B] [MeasurableSpace Ω]
    (σ : Measure S) (Q : Measure B) (P : Measure Ω) [IsProbabilityMeasure σ]
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P] (E : S → Set (B × Ω))
    (me : ∀ s,MeasurableSet (E s)) {η : ℝ} (cap : ∀ s,(Q.prod P).real (E s)≤η) :
    let fail w := (σ.prod Q).real {z : S × B | (z.2,w)∈E z.1}
    Integrable fail P ∧ (∫ w,fail w ∂P)≤η := by
  classical
  intro fail
  let f s w := Q.real {b | (b,w)∈E s}
  have fm s : Measurable (f s) := (measurable_measure_prodMk_right (μ:=Q) (me s)).ennreal_toReal
  have fi s : Integrable (f s) P := (integrable_const (1:ℝ)).mono' (fm s).aestronglyMeasurable
    (.of_forall (fun w => by rw [Real.norm_eq_abs,abs_of_nonneg (measureReal_nonneg)]; exact measureReal_le_one))
  have integrate s : (∫ w,f s w ∂P)=(Q.prod P).real (E s) := by
    rw [measureReal_def,Measure.prod_apply_symm (me s)]
    exact integral_toReal (measurable_measure_prodMk_right (μ:=Q) (me s)).aemeasurable
      (.of_forall fun _ => measure_lt_top _ _)
  have sections (w : Ω) : fail w=∑ s,σ.real {s}*f s w := by
    let G := {z : S × B | (z.2,w)∈E z.1}
    have mg : MeasurableSet G := by
      have union : G=⋃ s,({s} : Set S) ×ˢ {b | (b,w)∈E s} := by ext z; simp [G]
      rw [union]
      exact MeasurableSet.iUnion (fun s => (measurableSet_singleton s).prod
        ((me s).preimage (measurable_id.prodMk measurable_const)))
    change (σ.prod Q).real G=_
    rw [measureReal_def,Measure.prod_apply mg,←integral_toReal
      (measurable_measure_prodMk_left (ν:=Q) mg).aemeasurable (.of_forall fun _ => measure_lt_top _ _),
      integral_fintype _ Integrable.of_finite]
    rfl
  have weights : (∑ s : S,σ.real {s})=1 := by
    have h := integral_fintype (μ:=σ) (fun _ => (1:ℝ)) Integrable.of_finite
    simpa only [integral_const,measureReal_univ_eq_one,smul_eq_mul,mul_one] using h.symm
  have iff' : fail=(fun w => ∑ s,σ.real {s}*f s w) := funext sections
  rw [iff']
  refine ⟨integrable_finset_sum _ (fun s _ => (fi s).const_mul _),?_⟩
  rw [integral_finset_sum _ (fun s _ => (fi s).const_mul _)]
  simp_rw [integral_const_mul,integrate]
  exact (sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left (cap s) measureReal_nonneg)).trans_eq
    (by rw [←sum_mul,weights,one_mul])
end GTAll.Service
