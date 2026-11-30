import GTAll.EnumerationLoopMoment

namespace GTAll.Enumeration
open Finset MeasureTheory GTAll.Pairing GTAll.GraphPorts
open scoped Classical

abbrev OrderedDistinct (A : Type*) := (x : A) × {y : A // y≠x}

private theorem ordered_count (A : Type*) [Fintype A] [DecidableEq A] :
    Fintype.card (OrderedDistinct A)=(Fintype.card A).descFactorial 2 := by
  simp [OrderedDistinct,Fintype.card_sigma,Fintype.card_subtype_compl,Nat.descFactorial_succ]; ring

/-- A witness chooses the two distinct vertices in order, two stubs at each
vertex in order and checks the corresponding pairs. Four oriented witnesses
represent each unordered pair of parallel edges. -/
noncomputable def parallelPairCount {E V : Type*} [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]
    (owner : E → V) (f : Perfect E) : ℝ :=
  (∑ z : OrderedDistinct V,∑ p : OrderedDistinct (Port owner z.1),∑ q : OrderedDistinct (Port owner z.2.val),
    if f.val p.1.val=q.1.val ∧ f.val p.2.val.val=q.2.val.val then (1:ℝ) else 0)/4

/-- Exact intensity of paired parallel edges, with all sampling-without-replacement denominators. -/
theorem expected_parallel_pairs {E V : Type*} [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]
    [Nonempty (Perfect E)] [MeasurableSpace (Perfect E)] [DiscreteMeasurableSpace (Perfect E)]
    (owner : E → V) :
    let μ := (PMF.uniformOfFintype (Perfect E)).toMeasure
    let A (v : V) : ℝ := (Fintype.card (Port owner v)).descFactorial 2
    (∫ f,parallelPairCount owner f ∂μ)=
      (∑ z : OrderedDistinct V,A z.1*A z.2.val)/(4*((Fintype.card E-3:ℕ):ℝ)*((Fintype.card E-1:ℕ):ℝ)) := by
  classical
  intro μ A
  let N := ((Fintype.card E-3:ℕ):ℝ)*((Fintype.card E-1:ℕ):ℝ)
  have pair (z : OrderedDistinct V) (p : OrderedDistinct (Port owner z.1)) (q : OrderedDistinct (Port owner z.2.val)) :
      (∫ f : Perfect E,if f.val p.1.val=q.1.val ∧ f.val p.2.val.val=q.2.val.val then (1:ℝ) else 0 ∂μ)=1/N := by
    have diff (x : Port owner z.1) (y : Port owner z.2.val) : x.val≠y.val := by
      intro eq
      exact z.2.property ((y.property.symm.trans (congrArg owner eq.symm)).trans x.property)
    have xp : p.1.val≠p.2.val.val := fun h => p.2.property (Subtype.ext h.symm)
    have yq : q.1.val≠q.2.val.val := fun h => q.2.property (Subtype.ext h.symm)
    have law := exact_two_pairs (diff p.1 q.1) (diff p.2.val q.2.val) xp (diff p.1 q.2.val) (diff p.2.val q.1).symm yq
    rw [←integral_indicator_one MeasurableSet.of_discrete] at law
    simpa only [Set.indicator_apply,Set.mem_setOf_eq,μ,N] using law
  simp only [parallelPairCount,integral_div,integral_finset_sum _ (fun _ _ => Integrable.of_finite),pair,sum_const,card_univ,nsmul_eq_mul,ordered_count]
  calc _ = (∑ z : OrderedDistinct V,(A z.1*A z.2.val)/N)/4 := by
             congr 1
             apply sum_congr rfl
             intro z _
             dsimp only [A]; ring
       _ = _ := by rw [←sum_div]; dsimp only [N]; ring

end GTAll.Enumeration
