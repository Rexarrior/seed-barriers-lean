import GTAll.PrescribedHalfActivationAtom
import GTAll.PrescribedHalfDeficiencyRoom
import GTAll.PrescribedBrownianResidualWindow
namespace GTAll.Prescribed
open Set Filter Topology Real MeasureTheory ProbabilityTheory GTAll.ERCenter

/-- The original Brownian half-activation law under either printed margin. -/
theorem brownian_half_activation_either_margin (c C q β : ℝ) (cp : 0<c) (qp : 0<q) (βq : β<q)
    (βp : 0<β) (βhalf : β<1/2)
    (j : ∀ n,Fin n → ℕ) (graph : ∀ n,listGraphical (j n)) (d : ℕ → ℝ)
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (dg : Tendsto d atTop atTop)
    (a : ∀ n,Fin (n+1)) (degrees : ∀ᶠ n in atTop,(∀ i,0<j n i) ∧ mean (fun i => (j n i:ℝ))=d n ∧
      ∀ i,|(j n i:ℝ)-d n|≤C*sqrt (d n))
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n ∧ q≤(ν n).real {2})
    (margin : limsup (fun n => binomialDeficiency (j n) β (ν n)) atTop <1/2 ∨ (1/2:ℝ)<liminf (fun n => (ν n).real {2}) atTop)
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
        (fun z (i : Fin m) => ∑ k : Fin m, (if k ≤ i then z k else 0))) :
    let A n := K (j n) (d n) (thresholdCDF (ν n))
    let b' n := b (j n) (d n) (thresholdCDF (ν n))
    let U (n : ℕ) := brownianSeedUnit n (A n)
    let height (n : ℕ) := ((a n).val:ℝ)/U n
    let slope n := b' n*U n
    let f n := listIgnitionProbability (j n) (graph n) (ν n) ⌈(1/2:ℝ)*n⌉₊ (a n)
    (∀ x ℓ : ℝ,0<x → Tendsto slope atTop (𝓝 ℓ) → Tendsto height atTop (𝓝 x) →
      Tendsto f atTop (𝓝 (parabolicSurvival P B x ℓ)) ∧ parabolicSurvival P B x ℓ∈Set.Ioo 0 1) ∧
    (∀ H : ℝ,(∀ᶠ n : ℕ in atTop,|slope n|≤H) →
      (Tendsto height atTop (𝓝 0) → Tendsto f atTop (𝓝 0)) ∧
      (Tendsto height atTop atTop → Tendsto f atTop (𝓝 1))) := by
  rcases margin with deficiency | atom
  · let κ := min (q/2) (1/2)
    have kp : 0<κ := lt_min (half_pos qp) (by norm_num)
    have kq : κ<q := (min_le_left _ _).trans_lt (half_lt_self qp)
    obtain ⟨e,ep,paid,bound⟩ := half_residual_target_room d _ dg sparse
      (fun n => binomial_deficiency_at_most_one (j n) β (ν n)) deficiency
    exact brownian_window_at_residual_targets c C q β κ cp qp βp βq βhalf kp kq
      (fun n : ℕ => ⌈(1/2:ℝ)*n⌉₊) (fun _ => e) j graph d ν dg a degrees atoms sparse paid
      (bound.mono fun n h => ⟨ep,Nat.ceil_mono (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg (α:=ℝ) n)),h⟩)
      P B bm paths law gauss future blocks joint
  · exact half_activation_brownian_from_threshold_two c C β cp βp βhalf j graph d ν dg a degrees
      (atoms.mono fun _ h => ⟨h.1,h.2.1⟩) atom sparse P B bm paths law gauss future blocks joint
end GTAll.Prescribed
