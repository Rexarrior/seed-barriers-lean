import GTAll.PrescribedBrownianCoordinateInputs
import GTAll.PrescribedBrownianTerminalFromCompacts
import GTAll.PrescribedOriginalBrownianCompactSurvival
import GTAll.PrescribedBrownianSurvivalInterior
import GTAll.PrescribedBrownianGrowth
import GTAll.PrescribedGaussianDegreeList
import GTAll.PrescribedGlobalSurvival
namespace GTAll.Prescribed
open Finset Set MeasureTheory ProbabilityTheory Filter Topology Real GTAll.ClockMargins GTAll.Clocks GTAll.GraphPorts GTAll.ERCenter
local instance positiveBrownianSeedMeas (n : ℕ) : MeasurableSpace (Finset (Fin n)) := ⊤
local instance positiveBrownianSeedDiscrete (n : ℕ) : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩

/-- Positive finite-height part of (p-brownian) on the actual uniform
simple graph. Brownian inputs describe only original path continuity and
Gaussian independent increments. The compact, infinite-horizon and
terminal probability conclusions are all derived. -/
theorem original_graph_brownian_positive_height (c C q β κ : ℝ) (cp : 0<c) (qp : 0<q)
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
    let b' n := b (j n) (d n) (thresholdCDF (ν n))
    let U (n : ℕ) := brownianSeedUnit n (A n)
    Tendsto (fun n => ((a n).val:ℝ)/U n) atTop (𝓝 x) → Tendsto (fun n => b' n*U n) atTop (𝓝 ℓ) →
    Tendsto (fun n : ℕ => listIgnitionProbability (j n) (graph n) (ν n) ⌈κ*n⌉₊ (a n)) atTop (𝓝 (parabolicSurvival P B x ℓ)) ∧
      parabolicSurvival P B x ℓ∈Set.Ioo 0 1 := by
  classical
  intro A b' U height slope
  have ct := paths.mono (fun _ h => h.1)
  have βu : β<1 := βhalf.trans (by norm_num)
  refine ⟨?_,brownian_survival_in_unit_interval P B bm ct law gauss future blocks x ℓ xp⟩
  let f (ω : Ω) (t : ℝ) := x+B t ω-ℓ*t+t^2/2
  let v (R : ℕ) := P.real {ω | 0<sInf (f ω '' Icc 0 (R:ℝ))}
  have growth := gaussian_path_subquadratic P B bm ct law gauss future
  have glob := (compact_to_global_survival P B bm x ℓ xp (ct.and growth)).2.2
  let k n := listPairCount (j n) (graph n)
  let idx n := listPortIndex (j n) (graph n)
  let Gr (n : ℕ) := DegreeGraphs (fun e => (idx n e).1)
  letI (n : ℕ) : Fintype (Gr n) := Fintype.ofFinite _
  letI (n : ℕ) : Nonempty (Gr n) := (list_port_graphs_exact (j n) (graph n)).2
  letI (n : ℕ) : MeasurableSpace (Gr n) := ⊤
  letI (n : ℕ) : DiscreteMeasurableSpace (Gr n) := ⟨fun _ => trivial⟩
  apply original_brownian_terminal_from_compact_limits c C q β κ cp qp βp βq βu κp κq j d ν dg k idx a degrees atoms sparse x ℓ height slope v _ _ glob
  intro R rp
  have rr : 0<(R:ℝ) := by exact_mod_cast rp
  obtain ⟨ind,grid⟩ := compact_independent_brownian_coordinates P B blocks joint R rr
  exact original_brownian_compact_survival c C q β cp qp βp βq βu j d a ν k idx dg sparse degrees atoms P B bm R x ℓ rr xp
    (paths.mono fun _ h => ⟨h.1.mono (fun _ ht => ht.1),h.2⟩) (fun h ht => law h ht.1) ind grid height slope
end GTAll.Prescribed
