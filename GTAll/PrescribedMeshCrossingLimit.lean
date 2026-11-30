import GTAll.ReferenceFilteredWeakLimit
import GTAll.AnnealedGaussianTail
namespace GTAll.Prescribed
open MeasureTheory Filter Topology Set
open scoped BoundedContinuousFunction

/-- All points of the finite mesh must lie above their own barriers.
Joint weak convergence against bounded continuous functions gives the
actual intersection probability whenever the target has no mass on
the finitely many coordinate walls. -/
theorem finite_mesh_crossing_limit {I J : Type*} [Fintype I] {Ω : J → Type*} {Ξ : Type*}
    [∀ n,MeasurableSpace (Ω n)] [MeasurableSpace Ξ] (l : Filter J)
    (P : ∀ n,Measure (Ω n)) (Q : Measure Ξ) [∀ n,IsProbabilityMeasure (P n)] [IsProbabilityMeasure Q]
    (F : ∀ n,Ω n → I → ℝ) (Y : Ξ → I → ℝ) (fm : ∀ n,Measurable (F n)) (ym : Measurable Y)
    (weak : ∀ f : (I → ℝ) →ᵇ ℝ,Tendsto (fun n => ∫ z,f (F n z) ∂P n) l (𝓝 (∫ z,f (Y z) ∂Q)))
    (h : I → ℝ) (walls : ∀ i,Q {z | Y z i=h i}=0) :
    Tendsto (fun n => (P n).real {z | ∀ i,h i<F n z i}) l (𝓝 (Q.real {z | ∀ i,h i<Y z i})) := by
  classical
  let E := {x : I → ℝ | ∀ i,h i<x i}
  let D := {x : I → ℝ | ∀ i,h i≤x i}
  have eo : IsOpen E := by
    have eq : E=⋂ i,Function.eval i ⁻¹' Ioi (h i) := by ext x; simp [E]
    rw [eq]
    exact isOpen_iInter_of_finite (fun i => isOpen_Ioi.preimage (continuous_apply i))
  have dc : IsClosed D := by
    have eq : D=⋂ i,Function.eval i ⁻¹' Ici (h i) := by ext x; simp [D]
    rw [eq]
    exact isClosed_iInter (fun i => isClosed_Ici.preimage (continuous_apply i))
  let μ (n : J) : ProbabilityMeasure (I → ℝ) := ⟨(P n).map (F n),isProbabilityMeasure_map (fm n).aemeasurable⟩
  let ν : ProbabilityMeasure (I → ℝ) := ⟨Q.map Y,isProbabilityMeasure_map ym.aemeasurable⟩
  have cv : Tendsto μ l (𝓝 ν) := by
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro f
    have a (n) : (∫ x,f x ∂(μ n : Measure (I → ℝ)))=∫ z,f (F n z) ∂P n :=
      integral_map (fm n).aemeasurable f.continuous.aestronglyMeasurable
    have b : (∫ x,f x ∂(ν : Measure (I → ℝ)))=∫ z,f (Y z) ∂Q :=
      integral_map ym.aemeasurable f.continuous.aestronglyMeasurable
    simpa only [a,b] using weak f
  have cl : _root_.closure E⊆D := _root_.closure_minimal (fun _ hx i => (hx i).le) dc
  have cover : frontier E ⊆ ⋃ i : I,{x : I → ℝ | x i=h i} := by
    intro x hx
    have inD := cl hx.1
    have out : x∉E := eo.interior_eq ▸ hx.2
    by_contra miss
    apply out
    intro i
    exact lt_of_le_of_ne (inD i) (fun eq => miss (mem_iUnion.mpr ⟨i,eq.symm⟩))
  have nul : (ν : Measure (I → ℝ)) (frontier E)=0 := by
    apply measure_mono_null cover
    apply measure_iUnion_null
    intro i
    rw [show (ν : Measure (I → ℝ))=Q.map Y from rfl,Measure.map_apply ym (measurableSet_eq_fun (measurable_pi_apply i) measurable_const)]
    exact walls i
  have prob := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' cv nul
  have ans := (ENNReal.tendsto_toReal (measure_ne_top (ν : Measure (I → ℝ)) E)).comp prob
  change Tendsto (fun n => ((P n).map (F n)).real E) l (𝓝 ((Q.map Y).real E)) at ans
  simp only [map_measureReal_apply ym eo.measurableSet,fun n => map_measureReal_apply (fm n) eo.measurableSet] at ans
  exact ans
end GTAll.Prescribed
