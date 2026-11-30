import GTAll.PrescribedSequentialFiniteSlope
import GTAll.PrescribedResidualAllBoundedBudgets
namespace GTAll.Prescribed
open Set Filter Topology Real MeasureTheory ProbabilityTheory GTAll.Clocks GTAll.ClockMargins GTAll.GraphPorts GTAll.ERCenter
attribute [local instance] fullBrownianSeedMeas fullBrownianSeedDiscrete

/-- The sequential approximation simultaneously over the entire physical
budget grid on every graphical-list sequence with finite limiting slope.
Both the limiting drift and the prelimit target use the actual list. -/
theorem residual_sequential_window_at_finite_slope (c C q β κ : ℝ) (cp : 0<c) (qp : 0<q)
    (βp : 0<β) (βq : β<q) (βhalf : β<1/2) (κp : 0<κ) (κq : κ<q)
    (j : ∀ n,Fin n → ℕ) (graph : ∀ n,listGraphical (j n)) (d : ℕ → ℝ)
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (dg : Tendsto d atTop atTop)
    (degrees : ∀ᶠ n in atTop,(∀ i,0<j n i) ∧ mean (fun i => (j n i:ℝ))=d n ∧
      ∀ i,|(j n i:ℝ)-d n|≤C*sqrt (d n))
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n ∧ q≤(ν n).real {2})
    (sparse : Tendsto (fun n : ℕ => d n^4/n) atTop (𝓝 0))
    (target : ℕ → ℕ) (tol : ℕ → ℝ)
    (paid : Tendsto (fun n : ℕ => (n:ℝ)*(tol n)^2/(d n)^2) atTop atTop)
    (room : ∀ᶠ n : ℕ in atTop,0<tol n ∧ ⌈κ*n⌉₊≤target n ∧
      target n≤⌈(n:ℝ)-n*binomialDeficiency (j n) β (ν n)-n*tol n⌉₊)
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
        (fun z (i : Fin m) => ∑ k : Fin m, (if k ≤ i then z k else 0))) (ℓ : ℝ) :
    let A n := K (j n) (d n) (thresholdCDF (ν n))
    let D n := b (j n) (d n) (thresholdCDF (ν n))
    let U (n : ℕ) := brownianSeedUnit n (A n)
    let α n := sSup (GTAll.barrier (response (j n) (d n) (thresholdCDF (ν n))) '' Icc 0 β)
    let l n := D n*U n
    Tendsto l atTop (𝓝 ℓ) → ∀ ε>0,∀ᶠ n : ℕ in atTop,∀ a : Fin (n+1),
      |listIgnitionProbability (j n) (graph n) (ν n) (target n) a -
        parabolicSurvival P B (((a.val:ℝ)-n*α n)/U n+(max (l n) 0)^2/2) (l n)|<ε := by
  intro A D U α l slope ε ep
  have base := original_sequential_uniform_finite_slope c C q β κ cp qp βp βq βhalf κp κq j graph d ν dg degrees atoms
    sparse P B bm paths law gauss future blocks joint ℓ slope (ε/2) (half_pos ep)
  have bounded : ∀ᶠ n in atTop,|l n|≤|ℓ|+1 :=
    (slope.abs.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ t => t.le
  have diff := original_residual_gap_all_budgets_at_bounded_slope c C q β κ cp qp βp βq βhalf κp κq target tol
    j graph d ν dg degrees atoms paid room sparse P B bm paths law gauss future blocks joint (|ℓ|+1) bounded (ε/2) (half_pos ep)
  filter_upwards [base,diff] with n first gap
  exact fun a => (abs_sub_le _ (listIgnitionProbability (j n) (graph n) (ν n) ⌈κ*n⌉₊ a) _).trans_lt
    ((add_lt_add (gap a) (first a)).trans_eq (add_halves ε))
end GTAll.Prescribed
