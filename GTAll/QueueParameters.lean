import GTAll.QueueConcentration
import GTAll.ClockExpectation

namespace GTAll.Clocks

open MeasureTheory Finset GTAll.ClockQueue

/-- Every positive even total has the canonical end labeling required by the
    concentration theorem, and the manuscript's maximum is a positive common bound. -/
theorem queue_parameters {I : Type*} [Fintype I] [DecidableEq I] (d : I → ℕ)
    (pos : 0<∑ i,d i) (even : Even (∑ i,d i)) :
    ∃ k,0<endCount k ∧ Nonempty (Fin (endCount k) ≃ (Σ i,Fin (d i))) ∧
      0<((univ.sup d:ℕ):ℝ) ∧ ∀ i,(d i:ℝ)≤((univ.sup d:ℕ):ℝ) := by
  obtain ⟨k,eq⟩ := even
  have id : endCount k=∑ i,d i := by rw [endCount_eq,eq]; omega
  have upper (i) : d i≤univ.sup d := le_sup (mem_univ i)
  have positive : 0<univ.sup d := by
    by_contra! zero
    have each (i) : d i=0 := Nat.eq_zero_of_le_zero ((upper i).trans zero)
    simp [each] at pos
  exact ⟨k,id ▸ pos,⟨(Fin.castOrderIso id).toEquiv.trans (indexEnds d)⟩,by exact_mod_cast positive,fun i => by exact_mod_cast upper i⟩

/-- The deterministic profile in the maximal inequality is precisely the
    unconditional expectation of the inactive mass of the original rows. -/
theorem mean_profile_exact {I : Type*} [Fintype I] [DecidableEq I]
    [MeasurableSpace (Finset I)] [DiscreteMeasurableSpace (Finset I)]
    (d : I → ℕ) (ν : I → Measure ℕ) [∀ i,IsProbabilityMeasure (ν i)] {a : ℕ}
    (ha : a≤Fintype.card I) (u : ℝ) :
    let P := Measure.pi (fun i => clockRowLaw (d i) (ν i))
    (∫ w : Finset I × (∀ i,(Fin (d i) → ℝ) × ℕ), ∑ i,nonseedRow d w.1 u i (w.2 i) ∂(seeds a ha).prod P)=
      meanProfile d ν a u := by
  let P := Measure.pi (fun i => clockRowLaw (d i) (ν i))
  let Y := fun i (w : ∀ i,(Fin (d i) → ℝ) × ℕ) => inactiveEnds (d i) u (w i)
  have coord (i : I) := coordinate_law (fun i => clockRowLaw (d i) (ν i)) i
  have int (i) : Integrable (Y i) P := ((coord i).integrable_comp (inactive_integrable (d i) u (ν i)).aestronglyMeasurable).mpr (inactive_integrable _ u _)
  have marg (i) : (∫ w,Y i w ∂P)=rowMean d ν u i := by
    unfold rowMean
    rw [←(coord i).map_eq, integral_map (coord i).aemeasurable]
    simpa only [(coord i).map_eq] using (inactive_integrable (d i) u (ν i)).aestronglyMeasurable
  have res := unseeded_integral P a ha Y int
  simp_rw [marg] at res
  simpa only [meanProfile,nonseedRow,ite_not,Y] using res

end GTAll.Clocks
