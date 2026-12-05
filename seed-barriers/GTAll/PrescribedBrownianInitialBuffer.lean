import GTAll.PrescribedContinuumTerminalReflection
namespace GTAll.Prescribed
open Set Filter Topology MeasureTheory ProbabilityTheory

/-- A continuous Brownian path stays below any fixed positive barrier
and finishes below any prescribed level with strictly positive probability.
The quantitative gap is the Gaussian mass of the open interval between
the direct lower tail and its reflected endpoint. -/
theorem brownian_positive_initial_buffer {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (B : ℝ → Ω → ℝ) (bm : ∀ t,Measurable (B t)) {T : ℝ} (tp : 0<T)
    (ct : ∀ᵐ ω ∂P,ContinuousOn (fun t => B t ω) (Icc 0 T))
    (law : P.map (B T)=gaussianReal 0 T.toNNReal)
    (gauss : ∀ t∈Icc 0 T,P.map (fun ω => B T ω-B t ω)=gaussianReal 0 (T-t).toNNReal)
    (future : ∀ t∈Icc 0 T,∀ (I : Type) [Fintype I] (s : I → ℝ), (∀ i,s i∈Icc 0 t) →
      IndepFun (fun ω i => B (s i) ω) (fun ω => B T ω-B t ω) P) (a b : ℝ) (ap : 0<a) :
    0<P.real {ω | (∀ t∈Icc 0 T,B t ω≤a) ∧ B T ω<b} := by
  let X := B T
  let low := X ⁻¹' Iio b
  let tail := X ⁻¹' Iio (b-2*a)
  let gap := X ⁻¹' Ioo (b-2*a) b
  let hit := {ω | ∃ t∈Icc 0 T,a<B t ω}
  let safe := {ω | (∀ t∈Icc 0 T,B t ω≤a) ∧ B T ω<b}
  have xm : Measurable X := bm T
  have paid : P.real (hit∩low)≤P.real tail := by
    have reflected := negative_centered_gaussian P X xm _ law
    have eq : (fun ω => -X ω) ⁻¹' Ioi (2*a-b)=tail := by
      ext ω
      change 2*a-b < -X ω ↔ X ω < b-2*a
      constructor <;> intro h <;> linarith only [h]
    have symmetric : P.real (X ⁻¹' Ioi (2*a-b))=P.real tail := by
      rw [←eq,←map_measureReal_apply xm measurableSet_Ioi,←map_measureReal_apply xm.neg measurableSet_Ioi,reflected,law]
    exact (continuous_joint_terminal_reflection P B bm tp.le ct gauss future a b).trans_eq symmetric
  have gp : 0<P.real gap := by
    rw [show P.real gap=(gaussianReal 0 T.toNNReal).real (Ioo (b-2*a) b) by
      rw [←law,map_measureReal_apply xm measurableSet_Ioo]]
    apply lt_of_le_of_ne measureReal_nonneg
    intro zero
    have no := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp zero.symm
    have null := gaussianReal_absolutelyContinuous' (0:ℝ) (ne_of_gt (Real.toNNReal_pos.mpr tp)) no
    rw [Real.volume_Ioo,ENNReal.ofReal_eq_zero] at null
    linarith only [ap,null]
  have dis : Disjoint tail gap := Set.disjoint_left.mpr (fun _ ht hg => (not_lt_of_ge ht.le) hg.1)
  have proportion : P.real tail+P.real gap≤P.real low := by
    rw [←measureReal_union dis (xm measurableSet_Ioo)]
    exact measureReal_mono (fun _ h => h.elim (fun hh => hh.trans (by linarith only [ap] : b-2*a<b)) (fun hh => hh.2))
  have full : low⊆(hit∩low)∪safe := by
    intro ω h
    by_cases cross : ω∈hit
    · exact Or.inl ⟨cross,h⟩
    · exact Or.inr ⟨fun t ht => le_of_not_gt (fun high => cross ⟨t,ht,high⟩),h⟩
  have upper := (measureReal_mono (μ:=P) full).trans (measureReal_union_le _ _)
  change 0<P.real safe
  linarith only [proportion,upper,paid,gp]
end GTAll.Prescribed
