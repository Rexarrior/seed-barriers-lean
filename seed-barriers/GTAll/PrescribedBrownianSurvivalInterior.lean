import GTAll.PrescribedPositiveParabolicSurvival
import GTAll.PrescribedFutureCoordinates
namespace GTAll.Prescribed
open Set Filter Topology Real MeasureTheory ProbabilityTheory GTAll.Path

/-- The complete strict interior assertion for the limiting Brownian
probability in (p-brownian), from finite deterministic-coordinate laws.
In particular, the event at the minimum is not an input hypothesis. -/
theorem brownian_survival_in_unit_interval {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (B : ℝ → Ω → ℝ) (bm : ∀ t,Measurable (B t))
    (ct : ∀ᵐ ω ∂P,ContinuousOn (fun t => B t ω) (Ici 0))
    (law : ∀ T,0<T → P.map (B T)=gaussianReal 0 T.toNNReal)
    (gauss : ∀ T,0<T → ∀ t∈Icc 0 T,P.map (fun ω => B T ω-B t ω)=gaussianReal 0 (T-t).toNNReal)
    (future : ∀ T,0<T → ∀ t∈Icc 0 T,∀ (I : Type) [Fintype I] (s : I → ℝ), (∀ i,s i∈Icc 0 t) →
      IndepFun (fun ω i => B (s i) ω) (fun ω => B T ω-B t ω) P)
    (blocks : ∀ T,0<T → ∀ (I J : Type) [Fintype I] [Fintype J] (s : I → ℝ) (t : J → ℝ),
      (∀ i,s i∈Icc 0 T) → (∀ j,T≤t j) →
      IndepFun (fun ω i => B (s i) ω) (fun ω j => B (t j) ω-B T ω) P)
    (x ℓ : ℝ) (xp : 0<x) : parabolicSurvival P B x ℓ∈Ioo 0 1 := by
  refine ⟨parabolic_survival_pos P B bm ct law gauss future ?_ x ℓ xp,?_⟩
  · intro T tp
    let s (q : ℕ×ℕ) := (mesh tp.le q.1 q.2).val
    let t := cutSampleTime T
    let L (ω : Ω) (i : ℕ×ℕ) := B (s i) ω
    let R (ω : Ω) (j : ℕ×ℕ×ℕ) := B (t j) ω-B T ω
    have lm i : Measurable (fun ω => L ω i) := bm _
    have rm j : Measurable (fun ω => R ω j) := (bm _).sub (bm _)
    apply independent_future_of_finite_coordinates P L R lm (measurable_pi_lambda _ rm)
    intro E
    apply IndepFun.symm
    apply independent_future_of_finite_coordinates P R (fun ω (i : E) => L ω i.val) rm
      (measurable_pi_lambda _ (fun i => lm i.val))
    intro F
    exact (blocks T tp E F (fun i => s i.val) (fun j => t j.val)
      (fun i => (mesh tp.le i.val.1 i.val.2).property)
      (fun j => (mesh (le_add_of_nonneg_right (Nat.cast_nonneg j.val.1) : T≤T+(j.val.1:ℝ))
        j.val.2.1 j.val.2.2).property.1)).symm
  · exact parabolic_survival_lt_one P B (bm 1) (by simpa using law 1 zero_lt_one) x ℓ
end GTAll.Prescribed
