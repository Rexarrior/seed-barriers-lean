import GTAll.InterleavedLaw
import GTAll.CubeProbability

namespace GTAll.Marks
open Finset MeasureTheory Set
open Classical

/-- It suffices to reconstruct addresses of attained completed words.
For any one such word the selected distinct source bits force a
cylinder containing its fiber. The atom bounds sum to one, so every
individual bound is an equality. This avoids a surjectivity assumption
or a forward simulator for unattained target arrays. -/
theorem completed_address_fibers {I J : Type*} [Fintype I] [Fintype J]
    (μ : Measure Bool) [IsProbabilityMeasure μ] (F : (J → Bool) → I → Bool)
    (addr : (J → Bool) → I ↪ J) (reads : ∀ x i,F x i=x (addr x i))
    (determined : ∀ x y,F x=F y → addr x=addr y) :
    (Measure.pi (fun _ : J => μ)).map F=Measure.pi (fun _ : I => μ) := by
  let P := Measure.pi (fun _ : J => μ)
  let Q := Measure.pi (fun _ : I => μ)
  let D := P.map F
  haveI : IsProbabilityMeasure D := isProbabilityMeasure_map (measurable_of_countable F).aemeasurable
  have each (y : I → Bool) : D.real {y}≤Q.real {y} := by
    rw [show D.real {y}=P.real (F ⁻¹' {y}) from map_measureReal_apply (measurable_of_countable F) (measurableSet_singleton _)]
    by_cases attained : ∃ x,F x=y
    · obtain ⟨z,zh⟩ := attained
      let e := addr z
      have sub : F ⁻¹' {y}⊆(fun x i => x (e i)) ⁻¹' {y} := by
        intro x hx; change F x=y at hx
        change (fun i => x (e i))=y
        have same := determined x z (hx.trans zh.symm)
        funext i
        exact (congrArg x (congrArg (fun a : I ↪ J => a i) same.symm)).trans
          ((reads x i).symm.trans (congrFun hx i))
      apply (measureReal_mono (μ:=P) sub).trans_eq
      rw [←map_measureReal_apply (measurable_of_countable _) (measurableSet_singleton y)]
      exact congrArg (fun m : Measure (I → Bool) => m.real {y}) (independent_subset μ e)
    · have empty : F ⁻¹' {y}=∅ := by ext x; exact ⟨fun hx => (attained ⟨x,hx⟩).elim,False.elim⟩
      rw [empty,measureReal_empty]; exact measureReal_nonneg
  have eq : (∑ y : I → Bool,D.real {y})=∑ y : I → Bool,Q.real {y} := by
    simp only [sum_measureReal_singleton,coe_univ,measureReal_univ_eq_one]
  apply Measure.ext_of_singleton
  intro y
  have h := (sum_eq_sum_iff_of_le (fun i _ => each i)).mp eq y (mem_univ _)
  exact (ofReal_measureReal (measure_ne_top D {y})).symm.trans ((congrArg ENNReal.ofReal h).trans (ofReal_measureReal (measure_ne_top Q {y})))

end GTAll.Marks
