import GTAll.PrescribedSequentialHalfAtom
import GTAll.PrescribedHalfDeficiencyRoom
import GTAll.PrescribedSequentialResidualWindow
import GTAll.PrescribedNearFullTargetRoom
namespace GTAll.Prescribed
open Set Filter Topology Real Finset MeasureTheory ProbabilityTheory GTAll.ERCenter

/-- Full original half-activation corollary under either printed alternative. -/
theorem sequential_half_activation_either_margin (c C q β : ℝ) (cp : 0<c) (qp : 0<q)
    (βp : 0<β) (βq : β<q) (βhalf : β<1/2)
    (j : ∀ n,Fin n → ℕ) (graph : ∀ n,listGraphical (j n)) (d : ℕ → ℝ)
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (dg : Tendsto d atTop atTop)
    (degrees : ∀ᶠ n in atTop,(∀ i,0<j n i) ∧ mean (fun i => (j n i:ℝ))=d n ∧ ∀ i,|(j n i:ℝ)-d n|≤C*sqrt (d n))
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n ∧ q≤(ν n).real {2})
    (sparse : Tendsto (fun n : ℕ => d n^4/n) atTop (𝓝 0))
    (margin : limsup (fun n => binomialDeficiency (j n) β (ν n)) atTop<1/2 ∨ (1/2:ℝ)<liminf (fun n => (ν n).real {2}) atTop)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ → Ω → ℝ) (bm : ∀ t,Measurable (B t))
    (paths : ∀ᵐ ω ∂P,ContinuousOn (fun t => B t ω) (Ici 0) ∧ B 0 ω=0)
    (law : ∀ T,0<T → P.map (B T)=gaussianReal 0 T.toNNReal)
    (gauss : ∀ T,0<T → ∀ t∈Set.Icc 0 T,P.map (fun ω => B T ω-B t ω)=gaussianReal 0 (T-t).toNNReal)
    (future : ∀ T,0<T → ∀ t∈Set.Icc 0 T,∀ (I : Type) [Fintype I] (s : I → ℝ), (∀ i,s i∈Set.Icc 0 t) →
      IndepFun (fun ω i => B (s i) ω) (fun ω => B T ω-B t ω) P)
    (blocks : ∀ T,0<T → ∀ (I J : Type) [Fintype I] [Fintype J] (s : I → ℝ) (t : J → ℝ),
      (∀ i,s i∈Set.Icc 0 T) → (∀ j,T≤t j) →
      IndepFun (fun ω i => B (s i) ω) (fun ω j => B (t j) ω-B T ω) P)
    (joint : ∀ (m : ℕ) (v : Fin m → NNReal),
      P.map (fun ω (i : Fin m) => B (∑ k : Fin m, (if k ≤ i then (v k:ℝ) else 0)) ω)=
      (Measure.pi (fun k => gaussianReal 0 (v k))).map
        (fun z (i : Fin m) => ∑ k : Fin m, (if k ≤ i then z k else 0))) (L : ℝ) :
    let r (n : ℕ) : WindowPopulation n := ⟨j n,graph n,d n,⟨ν n,inferInstance⟩⟩
    (∀ᶠ n in atTop,L≤(r n).slope) →
    Tendsto (fun n => univ.sup' univ_nonempty (populationResidualBudgetError (r n) β ⌈(1/2:ℝ)*n⌉₊ P B)) atTop (𝓝 0) := by
  rcases margin with deficiency | atom
  · let κ := min (q/2) (1/2)
    have kp : 0<κ := lt_min (half_pos qp) (by norm_num)
    have kq : κ<q := (min_le_left _ _).trans_lt (half_lt_self qp)
    obtain ⟨e,ep,paid,bound⟩ := half_residual_target_room d _ dg sparse
      (fun n => binomial_deficiency_at_most_one (j n) β (ν n)) deficiency
    exact sequential_window_at_original_residual_targets c C q β κ cp qp βp βq βhalf kp kq j graph d ν dg degrees atoms sparse
      (fun n : ℕ => ⌈(1/2:ℝ)*n⌉₊) (fun _ => e) paid (bound.mono fun n h => ⟨ep,
        Nat.ceil_mono (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg (α:=ℝ) n)),h⟩)
      P B bm paths law gauss future blocks joint L
  · exact sequential_half_from_threshold_two c C β cp βp βhalf j graph d ν dg degrees (atoms.mono fun _ h => ⟨h.1,h.2.1⟩)
      atom sparse P B bm paths law gauss future blocks joint L
end GTAll.Prescribed
