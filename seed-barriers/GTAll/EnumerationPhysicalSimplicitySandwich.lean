import GTAll.EnumerationDefectFree
import GTAll.EnumerationLeadingDefectCost
import GTAll.EnumerationPhysicalLoopSites
namespace GTAll.Enumeration
open Finset MeasureTheory GTAll.Clocks GTAll.GraphPorts
open scoped Classical

private theorem parallel_witness_integral_count {E V : Type*} [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]
    (owner : E → V) (f : Perfect E) : ∃ m : ℕ,4*parallelPairCount owner f=(m:ℝ) := by
  classical
  let m : ℕ := ∑ z : OrderedDistinct V,∑ p : OrderedDistinct (Port owner z.1),∑ q : OrderedDistinct (Port owner z.2.val),
    if f.val p.1.val=q.1.val ∧ f.val p.2.val.val=q.2.val.val then 1 else 0
  refine ⟨m,?_⟩
  simp only [parallelPairCount,m,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  ring

/-- Two-sided void probability bounds for an actual residual pairing. The
lower bound counts distinct physical loop sites by a second Bonferroni
correction; the upper bound pays all oriented parallel witnesses. -/
theorem original_nonsimplicity_mass_sandwich {E V : Type*} [Fintype E] [LinearOrder E] [Fintype V] [DecidableEq V]
    [Nonempty (Perfect E)] [MeasurableSpace (Perfect E)] [DiscreteMeasurableSpace (Perfect E)]
    (owner : E → V) :
    let P := (PMF.uniformOfFintype (Perfect E)).toMeasure
    let T := ∑ v : V,((Fintype.card (Port owner v)).descFactorial 2:ℝ)
    let L₁ : ℝ := (Fintype.card E-1:ℕ)
    let L₃ : ℝ := (Fintype.card E-3:ℕ)
    let bad := P.real {f : Perfect E | ¬ SimpleEnds owner f.val}
    T/(2*L₁)-T^2/(8*L₃*L₁)≤bad ∧ bad≤T/(2*L₁)+T^2/(L₃*L₁) := by
  classical
  intro P T L₁ L₃ bad
  let seen := {f : Perfect E | ∃ x,owner x=owner (f.val x)}
  let broken := {f : Perfect E | ¬ SimpleEnds owner f.val}
  have lower : P.real seen≤bad := measureReal_mono (fun _ ⟨x,h⟩ simple => simple.noLoop x h)
  have loop := original_loop_probability_two_sided owner
  change 0≤T/(2*L₁)-P.real seen ∧ T/(2*L₁)-P.real seen≤T^2/(8*L₃*L₁) at loop
  refine ⟨(sub_le_comm.mp loop.2).trans lower,?_⟩
  have point (f : Perfect E) : broken.indicator (fun _ => (1:ℝ)) f≤
      seen.indicator (fun _ => (1:ℝ)) f+4*parallelPairCount owner f := by
    obtain ⟨m,hm⟩ := parallel_witness_integral_count owner f
    rw [hm]
    by_cases hs : f∈seen
    · rw [Set.indicator_of_mem hs]
      by_cases hb : f∈broken
      · rw [Set.indicator_of_mem hb]; exact le_add_of_nonneg_right (Nat.cast_nonneg m)
      · rw [Set.indicator_of_not_mem hb]; exact add_nonneg zero_le_one (Nat.cast_nonneg m)
    · rw [Set.indicator_of_not_mem hs,zero_add]
      by_cases hb : f∈broken
      · rw [Set.indicator_of_mem hb]
        have loops : loopCount owner f=0 := by
          have miss (v : V) (x y : Port owner v) : f.val x.val≠y.val := fun h =>
            hs ⟨x.val,x.property.trans (y.property.symm.trans (congrArg owner h.symm))⟩
          simp [loopCount,miss]
        have nz : m≠0 := by
          intro zero
          rw [zero,Nat.cast_zero] at hm
          exact hb ((simple_iff_zero_defects owner f).mpr ⟨loops,by linarith only [hm]⟩)
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr nz
      · rw [Set.indicator_of_not_mem hb]; exact Nat.cast_nonneg _
  have payment := integral_mono (μ:=P) Integrable.of_finite Integrable.of_finite point
  have ib : (∫ f,broken.indicator (fun _ => (1:ℝ)) f ∂P)=bad := integral_indicator_one MeasurableSet.of_discrete
  have il : (∫ f,seen.indicator (fun _ => (1:ℝ)) f ∂P)=P.real seen := integral_indicator_one MeasurableSet.of_discrete
  rw [ib,integral_add Integrable.of_finite Integrable.of_finite,il,integral_const_mul] at payment
  let A (v : V) : ℝ := (Fintype.card (Port owner v)).descFactorial 2
  have price := expected_parallel_pairs owner
  change (∫ f,parallelPairCount owner f ∂P)=(∑ z : OrderedDistinct V,A z.1*A z.2.val)/(4*L₃*L₁) at price
  rw [price,ordered_distinct_mass_eq] at payment
  have denom : 0≤L₃*L₁ := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have cap : 4*((T^2-∑ v,(A v)^2)/(4*L₃*L₁))≤T^2/(L₃*L₁) := by
    calc _ = (T^2-∑ v,(A v)^2)/(L₃*L₁) := by ring_nf
         _ ≤ _ := div_le_div_of_nonneg_right (sub_le_self _ (sum_nonneg (fun i _ => sq_nonneg _))) denom
  exact payment.trans (add_le_add (sub_nonneg.mp loop.1) cap)
end GTAll.Enumeration
