import GTAll.EnumerationDefectFree

namespace GTAll.Enumeration
open Finset MeasureTheory GTAll.Clocks GTAll.GraphPorts GTAll.Pairing
open scoped Classical

/-- A nonsimple pairing has a labelled loop witness or a labelled
parallel-pair witness. The right side is an integer even though both
defect counts are defined through normalized real-valued sums. -/
theorem nonsimple_witness_price {E V : Type*} [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]
    (owner : E → V) (f : Perfect E) :
    (if SimpleEnds owner f.val then (0:ℝ) else 1)≤2*loopCount owner f+4*parallelPairCount owner f := by
  classical
  let l : ℕ := ∑ v,∑ x : Port owner v,∑ y : Port owner v,if f.val x.val=y.val then 1 else 0
  let p : ℕ := ∑ z : OrderedDistinct V,∑ x : OrderedDistinct (Port owner z.1),
    ∑ y : OrderedDistinct (Port owner z.2.val),if f.val x.1.val=y.1.val ∧ f.val x.2.val.val=y.2.val.val then 1 else 0
  have li : 2*loopCount owner f=(l:ℝ) := by
    simp only [loopCount,l,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]; ring
  have pi : 4*parallelPairCount owner f=(p:ℝ) := by
    simp only [parallelPairCount,p,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]; ring
  rw [li,pi]
  split_ifs with yes
  · positivity
  · have nz : l+p≠0 := by
      intro eq
      have l0 : l=0 := by omega
      have p0 : p=0 := by omega
      rw [l0,Nat.cast_zero] at li
      rw [p0,Nat.cast_zero] at pi
      exact yes ((simple_iff_zero_defects owner f).mpr ⟨by linarith only [li],by linarith only [pi]⟩)
    exact_mod_cast (show 1≤l+p by omega)

/-- Finite bound for the failure of simplicity directly under the true
uniform pairing. Both denominators use sampling without replacement. -/
theorem original_defect_union_price {E V : Type*} [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]
    [Nonempty (Perfect E)] [MeasurableSpace (Perfect E)] [DiscreteMeasurableSpace (Perfect E)]
    (owner : E → V) :
    let μ := (PMF.uniformOfFintype (Perfect E)).toMeasure
    let A (v : V) : ℝ := (Fintype.card (Port owner v)).descFactorial 2
    μ.real {f : Perfect E | ¬SimpleEnds owner f.val}≤
      (∑ v,A v)/((Fintype.card E-1:ℕ):ℝ)+
      (∑ z : OrderedDistinct V,A z.1*A z.2.val)/(((Fintype.card E-3:ℕ):ℝ)*((Fintype.card E-1:ℕ):ℝ)) := by
  classical
  intro μ A
  let bad := {f : Perfect E | ¬SimpleEnds owner f.val}
  have cost (f : Perfect E) : bad.indicator (fun _ => (1:ℝ)) f≤2*loopCount owner f+4*parallelPairCount owner f := by
    simpa only [bad,Set.indicator_apply,Set.mem_setOf_eq,ite_not] using nonsimple_witness_price owner f
  calc _ = ∫ f,bad.indicator (fun _ => (1:ℝ)) f ∂μ := (integral_indicator_one MeasurableSet.of_discrete).symm
       _ ≤ _ := (integral_mono Integrable.of_finite Integrable.of_finite cost).trans_eq ?_
  rw [integral_add Integrable.of_finite Integrable.of_finite,integral_const_mul,integral_const_mul,
    expected_loop_count,expected_parallel_pairs]
  dsimp only [A]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end GTAll.Enumeration
