import GTAll.PrescribedOriginalFirstHitHazard
namespace GTAll.Clocks
open MeasureTheory Set Real

/-- Exact mean absolute fluctuation on the original clock/threshold row
and the explicit linear-in-time bound used before the maximal inequality. -/
theorem first_hit_absolute_mean (j : ℕ) (ν : Measure ℕ) [IsProbabilityMeasure ν] {u : ℝ} (un : 0≤u) :
    let P := clockRowLaw j ν
    let p := firstHitCDF j (ν.real {1}) u
    let X := fun z => |(if firstOrdinaryHit j u z then (1:ℝ) else 0)-p|
    (∫ z,X z ∂P)=2*p*(1-p) ∧ (∫ z,X z ∂P)≤2*ν.real {1}*j*u := by
  intro P p X
  let b := firstOrdinaryHit j u
  let Q := P.map b
  letI : IsProbabilityMeasure Q := isProbabilityMeasure_map (first_ordinary_hit_measurable j u).aemeasurable
  have hit : Q.real {true}=p := (physical_first_hit_cdf_derivative j ν u).1 un
  have pn : 0≤p := hit ▸ measureReal_nonneg
  have pu : p≤1 := hit ▸ measureReal_le_one
  have miss : Q.real {false}=1-p := by
    rw [show ({false}:Set Bool)={true}ᶜ by ext z; cases z <;> decide,measureReal_compl (measurableSet_singleton _),measureReal_univ_eq_one,hit]
  let f (b : Bool) := |(if b then (1:ℝ) else 0)-p|
  have eq : (∫ z,X z ∂P)=2*p*(1-p) := by
    change (∫ z,f (b z) ∂P)=_
    rw [←integral_map (first_ordinary_hit_measurable j u).aemeasurable (measurable_of_countable f).aestronglyMeasurable]
    change (∫ b,f b ∂Q)=_
    rw [integral_fintype _ Integrable.of_finite,Fintype.sum_bool]
    simp only [smul_eq_mul,f,if_true,if_false,Bool.false_eq_true,zero_sub,abs_neg,abs_of_nonneg pn,
      abs_of_nonneg (sub_nonneg.mpr pu),hit,miss]
    ring
  have expBound := add_one_le_exp (-(j:ℝ)*u)
  have chance : p≤ν.real {1}*((j:ℝ)*u) :=
    mul_le_mul_of_nonneg_left (by linarith only [expBound]) measureReal_nonneg
  refine ⟨eq,?_⟩
  rw [eq]
  nlinarith only [chance,sq_nonneg p]
end GTAll.Clocks
