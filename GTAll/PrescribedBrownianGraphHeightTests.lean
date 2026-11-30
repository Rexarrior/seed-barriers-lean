import GTAll.PrescribedBrownianBoundedCompactTests
import GTAll.PrescribedTerminalLimitBounds
import GTAll.PrescribedBrownianCoordinateInputs
import GTAll.PrescribedBrownianTerminalFromCompacts
import GTAll.PrescribedOriginalBrownianCompactSurvival
import GTAll.PrescribedBrownianSurvivalInterior
import GTAll.PrescribedBrownianGrowth
import GTAll.PrescribedGaussianDegreeList
import GTAll.PrescribedGlobalSurvival
namespace GTAll.Prescribed
open Finset Set MeasureTheory ProbabilityTheory Filter Topology Real GTAll.ClockMargins GTAll.Clocks GTAll.GraphPorts GTAll.ERCenter
local instance graphHeightSeedMeas (n : ℕ) : MeasurableSpace (Finset (Fin n)) := ⊤
local instance graphHeightSeedDiscrete (n : ℕ) : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩

/-- For a positive fixed normalized seed size and a possibly oscillating
bounded slope, the terminal law on the actual graph lies between the
two global Brownian tests. The radius is sent to infinity after the
initial height is chosen. -/
theorem original_graph_brownian_height_tests (c C q β κ : ℝ) (cp : 0<c) (qp : 0<q)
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
    (x H : ℝ) (xp : 0<x) :
    let A n := K (j n) (d n) (thresholdCDF (ν n))
    let b' n := b (j n) (d n) (thresholdCDF (ν n))
    let U (n : ℕ) := brownianSeedUnit n (A n)
    Tendsto (fun n => ((a n).val:ℝ)/U n) atTop (𝓝 x) → (∀ᶠ n in atTop,|b' n*U n|≤H) →
    ∀ ε>0,∀ᶠ n in atTop,
      parabolicSurvival P B (x/2) H-ε≤listIgnitionProbability (j n) (graph n) (ν n) ⌈κ*n⌉₊ (a n) ∧
      listIgnitionProbability (j n) (graph n) (ν n) ⌈κ*n⌉₊ (a n)≤parabolicSurvival P B (2*x) (-H)+ε := by
  classical
  intro A b' U height signed ε ep
  have ct := paths.mono (fun _ h => h.1)
  have βu : β<1 := βhalf.trans (by norm_num)
  have growth := gaussian_path_subquadratic P B bm ct law gauss future
  let pr (y ℓ : ℝ) (R : ℕ) := P.real {ω | 0<sInf ((fun s => y+B s ω-ℓ*s+s^2/2) '' Icc 0 (R:ℝ))}
  have low := (compact_to_global_survival P B bm (x/2) H (half_pos xp) (ct.and growth)).2.2
  have high := (compact_to_global_survival P B bm (2*x) (-H) (by positivity) (ct.and growth)).2.2
  let k n := listPairCount (j n) (graph n)
  let idx n := listPortIndex (j n) (graph n)
  let Gr (n : ℕ) := DegreeGraphs (fun e => (idx n e).1)
  letI (n : ℕ) : Fintype (Gr n) := Fintype.ofFinite _
  letI (n : ℕ) : Nonempty (Gr n) := (list_port_graphs_exact (j n) (graph n)).2
  letI (n : ℕ) : MeasurableSpace (Gr n) := ⊤
  letI (n : ℕ) : DiscreteMeasurableSpace (Gr n) := ⟨fun _ => trivial⟩
  obtain ⟨lo,_,_,lp,_,_,model⟩ := true_prescribed_maximizer c C q β qp βp βq βu
  have bound : ∀ᶠ n : ℕ in atTop,((a n).val:ℝ)≤(x+1)*U n := by
    filter_upwards [dg.eventually model,dg.eventually_gt_atTop 0,degrees,atoms,eventually_gt_atTop (0:ℕ),
      height.eventually (gt_mem_nhds (lt_add_one x))] with n h dp dd aa nz room
    have coef := (h n nz (j n) dd.1 dd.2.1 dd.2.2 (ν n) aa.1 aa.2.1 aa.2.2).1
    have un := brownian_units (show 0<(n:ℝ) by exact_mod_cast nz) ((mul_pos lp (sq_pos_of_pos dp)).trans_le coef)
    exact ((div_lt_iff₀ un.1).mp room).le
  obtain ⟨Z,zp,gap⟩ := physical_graph_terminal_radius_gap c C q β κ cp qp βp βq βu κp κq j d ν dg k idx a degrees atoms sparse
    (x+1) H (by positivity) (bound.and signed)
  let G (n : ℕ) := listIgnitionProbability (j n) (graph n) (ν n) ⌈κ*n⌉₊ (a n)
  let compact (R n : ℕ) := (inputLaw (j n) (fun _ => ν n) (a n) (by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ (a n).isLt)).real
    (passedPhysicalHorizon (idx n) (R*brownianClockUnit n (A n)))
  apply terminal_bounds_from_compact_tests G compact (pr (x/2) H) (pr (2*x) (-H)) _ _ (3*Z) (max 1 (16*H)) low high _ gap ε ep
  intro R rp
  have rr : 0<(R:ℝ) := by exact_mod_cast rp
  obtain ⟨ind,grid⟩ := compact_independent_brownian_coordinates P B blocks joint R rr
  exact original_compact_bounded_slope_tests c C q β cp qp βp βq βu j d a ν k idx dg sparse degrees atoms P B bm R x H rr xp
    (paths.mono fun _ h => ⟨h.1.mono (fun _ ht => ht.1),h.2⟩) (fun h ht => law h ht.1) ind grid height signed
end GTAll.Prescribed
