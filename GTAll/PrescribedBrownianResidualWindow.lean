import GTAll.PrescribedResidualAllBoundedBudgets
namespace GTAll.Prescribed
open Finset Set MeasureTheory ProbabilityTheory Filter Topology Real GTAll.ClockMargins GTAll.Clocks GTAll.GraphPorts GTAll.ERCenter

/-- All three original Brownian conclusions for the moving residual target. -/
theorem brownian_window_at_residual_targets (c C q β κ : ℝ) (cp : 0<c) (qp : 0<q)
    (βp : 0<β) (βq : β<q) (βhalf : β<1/2) (κp : 0<κ) (κq : κ<q) (target : ℕ → ℕ) (tol : ℕ → ℝ)
    (j : ∀ n,Fin n → ℕ) (graph : ∀ n,listGraphical (j n)) (d : ℕ → ℝ)
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (dg : Tendsto d atTop atTop)
    (a : ∀ n,Fin (n+1)) (degrees : ∀ᶠ n in atTop,(∀ i,0<j n i) ∧ mean (fun i => (j n i:ℝ))=d n ∧
      ∀ i,|(j n i:ℝ)-d n|≤C*sqrt (d n))
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n ∧ q≤(ν n).real {2})
    (sparse : Tendsto (fun n : ℕ => d n^4/n) atTop (𝓝 0))
    (precision : Tendsto (fun n : ℕ => (n:ℝ)*(tol n)^2/(d n)^2) atTop atTop)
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
        (fun z (i : Fin m) => ∑ k : Fin m, (if k ≤ i then z k else 0))) :
    let A n := K (j n) (d n) (thresholdCDF (ν n))
    let b' n := b (j n) (d n) (thresholdCDF (ν n))
    let U (n : ℕ) := brownianSeedUnit n (A n)
    let height (n : ℕ) := ((a n).val:ℝ)/U n
    let slope n := b' n*U n
    let f n := listIgnitionProbability (j n) (graph n) (ν n) (target n) (a n)
    (∀ x ℓ : ℝ,0<x → Tendsto slope atTop (𝓝 ℓ) → Tendsto height atTop (𝓝 x) →
      Tendsto f atTop (𝓝 (parabolicSurvival P B x ℓ)) ∧ parabolicSurvival P B x ℓ∈Set.Ioo 0 1) ∧
    (∀ H : ℝ,(∀ᶠ n : ℕ in atTop,|slope n|≤H) →
      (Tendsto height atTop (𝓝 0) → Tendsto f atTop (𝓝 0)) ∧
      (Tendsto height atTop atTop → Tendsto f atTop (𝓝 1))) := by
  intro A b' U height slope f
  let old n := listIgnitionProbability (j n) (graph n) (ν n) ⌈κ*n⌉₊ (a n)
  have window := brownian_window_for_graphical_degree_lists c C q β κ cp qp βp βq βhalf κp κq j graph d ν dg a degrees atoms sparse P B bm paths law gauss future blocks joint
  have diff (H : ℝ) (bounded : ∀ᶠ n in atTop,|slope n|≤H) :
      Tendsto (fun n => dist (old n) (f n)) atTop (𝓝 0) := by
    have close := original_residual_gap_all_budgets_at_bounded_slope c C q β κ cp qp βp βq βhalf κp κq
      target tol j graph d ν dg degrees atoms precision room sparse P B bm paths law gauss future blocks joint H bounded
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    filter_upwards [close ε ep] with n paid
    rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg,dist_comm,Real.dist_eq]
    exact paid (a n)
  constructor
  · intro x ℓ xp sl ht
    have h := window.1 x ℓ xp sl ht
    have cap : ∀ᶠ n in atTop,|slope n|≤|ℓ|+1 :=
      (sl.abs.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ t => t.le
    exact ⟨h.1.congr_dist (diff _ cap),h.2⟩
  · intro H bound
    have h := window.2 H bound
    exact ⟨fun z => (h.1 z).congr_dist (diff H bound),fun z => (h.2 z).congr_dist (diff H bound)⟩
end GTAll.Prescribed
