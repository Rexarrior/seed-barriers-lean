import GTAll.PrescribedSequentialWindow
import GTAll.PrescribedHalfActivationAtom
namespace GTAll.Prescribed
open Finset Set Filter Topology Real MeasureTheory ProbabilityTheory GTAll.ERCenter

/-- Full uniform sequential window for reaching at least half the population
under the second-atom alternative, including oscillating slopes. -/
theorem sequential_half_from_threshold_two (c C β : ℝ) (cp : 0<c)
    (βp : 0<β) (βhalf : β<1/2)
    (j : ∀ n,Fin n → ℕ) (graph : ∀ n,listGraphical (j n)) (d : ℕ → ℝ)
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (dg : Tendsto d atTop atTop)
    (degrees : ∀ᶠ n in atTop,(∀ i,0<j n i) ∧ mean (fun i => (j n i:ℝ))=d n ∧ ∀ i,|(j n i:ℝ)-d n|≤C*sqrt (d n))
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n )
    (gap : (1/2:ℝ)<liminf (fun n => (ν n).real {2}) atTop)
    (sparse : Tendsto (fun n : ℕ => d n^4/n) atTop (𝓝 0))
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
    Tendsto (fun n => univ.sup' univ_nonempty (populationBudgetError (r n) β (1/2) P B)) atTop (𝓝 0) := by
  obtain ⟨q,qp,paid⟩ := half_target_margin_of_liminf ν gap
  exact sequential_window_for_graphical_degree_lists c C q β (1/2) cp ((by norm_num : (0:ℝ)<1/2).trans qp)
    βp (βhalf.trans qp) βhalf (by norm_num) qp j graph d ν dg degrees
    ((atoms.and paid).mono fun _ h => ⟨h.1.1,h.1.2,h.2⟩) sparse P B bm paths law gauss future blocks joint L
end GTAll.Prescribed
