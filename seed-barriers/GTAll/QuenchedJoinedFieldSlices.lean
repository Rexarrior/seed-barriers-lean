import GTAll.QuenchedPrivateDelaySlices
import GTAll.DeadlinePhysicalRows
namespace GTAll.Service
open Finset MeasureTheory GTAll.Marks GTAll.Revealment
open Classical

/-- Integrating a bounded graph-and-filler error over a numerical clock
law charges an exceptional event on the free graph and the clocks once.
The fillers are independent Bernoulli cell coordinates under the joint law. -/
theorem joined_field_error_price {I J Ω : Type*} [Fintype I] [Fintype J] [MeasurableSpace Ω]
    (ν : Measure Bool) [IsProbabilityMeasure ν] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Bits (I⊕J) → Ω → ℝ) (ym : ∀ x,Measurable (Y x))
    (yb : ∀ x ω,0≤Y x ω ∧ Y x ω≤4) (E : Set (Bits I × Ω)) (em : MeasurableSet E) (c r : ℝ) :
    let P := Measure.pi (fun _ : I⊕J => ν)
    let Q := Measure.pi (fun _ : I => ν)
    (∀ ω,(∫ x,Y x ω ∂P)≤c+r*P.real {x | ((fun i => x (.inl i)),ω)∈E}) →
    (∫ z,Y z.1 z.2 ∂P.prod μ)≤c+r*(Q.prod μ).real E := by
  intro P Q point
  let pull (x : Bits (I⊕J)) (i : I) := x (.inl i)
  have marg : P.map pull=Q := independent_subset ν (⟨Sum.inl,Sum.inl_injective⟩ : I ↪ I⊕J)
  let e ω := Q.real {b | (b,ω)∈E}
  have sec ω : P.real {x | (pull x,ω)∈E}=e ω := by
    have m : MeasurableSet {b : Bits I | (b,ω)∈E} := em.preimage (measurable_id.prodMk measurable_const)
    dsimp only [e,measureReal_def]
    rw [←marg,Measure.map_apply (measurable_of_countable pull) m]
    rfl
  have me : Measurable e := (measurable_measure_prodMk_right (μ:=Q) em).ennreal_toReal
  have ie : Integrable e μ := (integrable_const (1:ℝ)).mono' me.aestronglyMeasurable
    (.of_forall fun w => by rw [Real.norm_eq_abs,abs_of_nonneg (measureReal_nonneg : 0≤e w)]; exact measureReal_le_one)
  have pi : (∫ w,e w ∂μ)=(Q.prod μ).real E := by
    rw [measureReal_def,Measure.prod_apply_symm em]
    exact integral_toReal (measurable_measure_prodMk_right (μ:=Q) em).aemeasurable (.of_forall fun _ => measure_lt_top _ _)
  have mY : Measurable (fun z : Bits (I⊕J) × Ω => Y z.1 z.2) :=
    (measurable_from_prod_countable (f:=fun z : Ω × Bits (I⊕J) => Y z.2 z.1) ym).comp measurable_swap
  have iY : Integrable (fun z : Bits (I⊕J) × Ω => Y z.1 z.2) (P.prod μ) :=
    (integrable_const (4:ℝ)).mono' mY.aestronglyMeasurable (.of_forall fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (yb _ _).1]; exact (yb _ _).2)
  rw [integral_prod_symm _ iY]
  have priced ω : (∫ x,Y x ω ∂P)≤c+r*e ω := by
    rw [←sec ω]; exact point ω
  exact (integral_mono iY.swap.integral_prod_left ((integrable_const _).add (ie.const_mul r)) priced).trans_eq
    (by change (∫ w,c+r*e w ∂μ)=_; rw [integral_add (integrable_const c) (ie.const_mul r),integral_const_mul,pi]; simp)
end GTAll.Service
