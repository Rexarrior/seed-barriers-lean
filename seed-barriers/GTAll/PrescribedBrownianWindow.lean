import GTAll.PrescribedBrownianPositiveHeightLaw
import GTAll.PrescribedBrownianGraphHeightTests
import GTAll.PrescribedBrownianExtremeBudgets
import GTAll.PrescribedBrownianHeightExtremesFromMotion
namespace GTAll.Prescribed
open Finset Set MeasureTheory ProbabilityTheory Filter Topology Real GTAll.ClockMargins GTAll.Clocks GTAll.GraphPorts GTAll.ERCenter
local instance fullBrownianSeedMeas (n : ℕ) : MeasurableSpace (Finset (Fin n)) := ⊤
local instance fullBrownianSeedDiscrete (n : ℕ) : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩

/-- All three clauses of the Brownian window for the original labelled
simple graph and uniform exact-size seeds. The extremal clauses allow
oscillating bounded signed slopes. Brownian hypotheses only concern
the unshifted motion, its sample paths and independent Gaussian increments. -/
theorem brownian_window_for_graphical_degree_lists (c C q β κ : ℝ) (cp : 0<c) (qp : 0<q)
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
        (fun z (i : Fin m) => ∑ k : Fin m, (if k ≤ i then z k else 0))) :
    let A n := K (j n) (d n) (thresholdCDF (ν n))
    let b' n := b (j n) (d n) (thresholdCDF (ν n))
    let U (n : ℕ) := brownianSeedUnit n (A n)
    let height (n : ℕ) := ((a n).val:ℝ)/U n
    let slope n := b' n*U n
    let f n := listIgnitionProbability (j n) (graph n) (ν n) ⌈κ*n⌉₊ (a n)
    (∀ x ℓ : ℝ,0<x → Tendsto slope atTop (𝓝 ℓ) → Tendsto height atTop (𝓝 x) →
      Tendsto f atTop (𝓝 (parabolicSurvival P B x ℓ)) ∧ parabolicSurvival P B x ℓ∈Set.Ioo 0 1) ∧
    (∀ H : ℝ,(∀ᶠ n : ℕ in atTop,|slope n|≤H) →
      (Tendsto height atTop (𝓝 0) → Tendsto f atTop (𝓝 0)) ∧
      (Tendsto height atTop atTop → Tendsto f atTop (𝓝 1))) := by
  classical
  intro A b' U height slope f
  constructor
  · intro x ℓ xp sl ht
    exact original_graph_brownian_positive_height c C q β κ cp qp βp βq βhalf κp κq j graph d ν dg a degrees atoms sparse P B bm
      paths law gauss future blocks joint x ℓ xp ht sl
  intro H bound
  have βu : β<1 := βhalf.trans (by norm_num)
  obtain ⟨lo,_,_,lp,_,_,model⟩ := true_prescribed_maximizer c C q β qp βp βq βu
  have coef : ∀ᶠ n : ℕ in atTop,lo*(d n)^2≤A n ∧ A n≤4*(d n)^2 := by
    filter_upwards [dg.eventually model,degrees,atoms,eventually_gt_atTop (0:ℕ)] with n ms dl as nz
    have v := ms n nz (j n) dl.1 dl.2.1 dl.2.2 (ν n) as.1 as.2.1 as.2.2
    exact ⟨v.1,v.2.1⟩
  have scales := brownian_scales lp dg sparse coef
  let F n := listIgnitionProbability (j n) (graph n) (ν n) ⌈κ*n⌉₊
  have mono (n : ℕ) : Monotone (F n) := by
    let Gr := DegreeGraphs (fun e => (listPortIndex (j n) (graph n) e).1)
    letI : Fintype Gr := Fintype.ofFinite _
    letI : Nonempty Gr := (list_port_graphs_exact (j n) (graph n)).2
    letI : MeasurableSpace Gr := ⊤
    letI : DiscreteMeasurableSpace Gr := ⟨fun _ => trivial⟩
    exact prescribed_ignition_monotone (j n) (fun _ => ν n) (listPortIndex (j n) (graph n)) _
  have mass (n : ℕ) (k : Fin (n+1)) : 0≤F n k ∧ F n k≤1 := by
    dsimp only [F,listIgnitionProbability,prescribedIgnition]
    exact ⟨measureReal_nonneg,measureReal_le_one⟩
  let low y := parabolicSurvival P B (y/2) H
  let high y := parabolicSurvival P B (2*y) (-H)
  apply brownian_extremes_from_rounded_tests U scales.1 scales.2.1 F mono mass low high _ _ _ a
  · intro ε ep
    let e (n : ℕ) := (1:ℝ)/((n:ℝ)+1)
    have zeroLimit := (brownian_heights_from_motion P B bm paths law gauss future e (fun _ => -H) (-H)).1 tendsto_one_div_add_atTop_nhds_zero_nat (.of_forall (fun _ => le_rfl))
    obtain ⟨n,small⟩ := (zeroLimit.eventually (gt_mem_nhds ep)).exists
    have positive : 0<e n := by dsimp only [e]; positivity
    refine ⟨e n/2,half_pos positive,?_⟩
    simpa only [high,show 2*(e n/2)=e n by ring] using small
  · intro ε ep
    have big : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := tendsto_atTop_mono
      (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
    have large := (brownian_heights_from_motion P B bm paths law gauss future (fun n : ℕ => (n:ℝ)+1) (fun _ => H) H).2 big (.of_forall (fun _ => le_rfl))
    obtain ⟨n,price⟩ := (large.eventually (lt_mem_nhds (show 1-ε<1 by linarith))).exists
    refine ⟨2*((n:ℝ)+1),by positivity,?_⟩
    simpa only [low,show 2*((n:ℝ)+1)/2=(n:ℝ)+1 by ring] using price
  · intro y yp ε ep
    have h := (brownian_rounded_height U scales.1 scales.2.1 y yp).2
    exact original_graph_brownian_height_tests c C q β κ cp qp βp βq βhalf κp κq j graph d ν dg (fun n => brownianTestBudget n (U n) y)
      degrees atoms sparse P B bm paths law gauss future blocks joint y H yp h bound ε ep
end GTAll.Prescribed
