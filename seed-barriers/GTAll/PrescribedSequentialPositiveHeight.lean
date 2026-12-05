import GTAll.PrescribedBrownianPositiveHeightLaw
import GTAll.PrescribedBoundedSlopeCenterLimit
import GTAll.PrescribedSurvivalParameterContinuity
namespace GTAll.Prescribed
open Set MeasureTheory ProbabilityTheory Filter Topology Real GTAll.Clocks GTAll.ClockMargins GTAll.GraphPorts GTAll.ERCenter

/-- On an original graphical-list sequence with a positive finite limiting
seed height and converging slope, replacing the ignition probability by
the manuscript's moving-center Brownian profile gives vanishing error. -/
theorem original_sequential_cut_at_positive_height (c C q β κ : ℝ) (cp : 0<c) (qp : 0<q)
    (βp : 0<β) (βq : β<q) (βhalf : β<1/2) (κp : 0<κ) (κq : κ<q)
    (j : ∀ n,Fin n → ℕ) (graph : ∀ n,listGraphical (j n)) (d : ℕ → ℝ)
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (dg : Tendsto d atTop atTop)
    (a : ∀ n,Fin (n+1)) (degrees : ∀ᶠ n in atTop,(∀ i,0<j n i) ∧ mean (fun i => (j n i:ℝ))=d n ∧
      ∀ i,|(j n i:ℝ)-d n|≤C*sqrt (d n))
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n ∧ q≤(ν n).real {2})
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
        (fun z (i : Fin m) => ∑ k : Fin m, (if k ≤ i then z k else 0)))
    (x ℓ : ℝ) (xp : 0<x) :
    let A n := K (j n) (d n) (thresholdCDF (ν n))
    let D n := b (j n) (d n) (thresholdCDF (ν n))
    let U (n : ℕ) := brownianSeedUnit n (A n)
    let α n := sSup (GTAll.barrier (response (j n) (d n) (thresholdCDF (ν n))) '' Icc 0 β)
    let l n := D n*U n
    let y n := (((a n).val:ℝ)-n*α n)/U n+(max (l n) 0)^2/2
    Tendsto (fun n => ((a n).val:ℝ)/U n) atTop (𝓝 x) → Tendsto l atTop (𝓝 ℓ) →
    Tendsto (fun n : ℕ => |listIgnitionProbability (j n) (graph n) (ν n) ⌈κ*n⌉₊ (a n) -
      parabolicSurvival P B (y n) (l n)|) atTop (𝓝 0) := by
  intro A D U α l y height slope
  have βu : β<1 := βhalf.trans (by norm_num)
  have cap : ∀ᶠ n in atTop,|l n|≤|ℓ|+1 := (slope.abs.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ h => h.le
  have disp := original_bounded_slope_center_error c C q β qp βp βq βu j d ν dg sparse degrees atoms (|ℓ|+1) cap
  have difference : Tendsto (fun n => y n-((a n).val:ℝ)/U n) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    filter_upwards [disp ε ep] with n paid
    simpa only [Real.dist_eq,sub_zero] using paid ((a n).val:ℝ)
  have yh : Tendsto y atTop (𝓝 x) := by
    have z := difference.add height
    simpa only [sub_add_cancel,zero_add] using z
  have ct := paths.mono fun _ h => h.1
  have growth := gaussian_path_subquadratic P B bm ct law gauss future
  have regular := (ct.and growth).and (paths.mono fun _ h => h.2)
  have after (h : ℝ) (hp : 0<h) (I : Type) [Fintype I] (s : I → ℝ) (hs : ∀ i,h≤s i) :
      IndepFun (fun ω i => B (s i) ω-B h ω) (B h) P :=
    (blocks h hp Unit I (fun _ => h) s (fun _ => ⟨hp.le,le_rfl⟩) hs).symm.comp measurable_id (measurable_pi_apply ())
  have curve := brownian_persistence_parameter_limit P B bm regular law after x ℓ xp y l yh slope
  have graphLaw := (original_graph_brownian_positive_height c C q β κ cp qp βp βq βhalf κp κq j graph d ν dg a degrees atoms
    sparse P B bm paths law gauss future blocks joint x ℓ xp height slope).1
  simpa only [sub_self,abs_zero] using (graphLaw.sub curve).abs
end GTAll.Prescribed
