import GTAll.PrescribedResidualBudgetTail
import GTAll.PrescribedResidualBoundedHeights
namespace GTAll.Prescribed
open Finset Set MeasureTheory ProbabilityTheory Filter Topology Real GTAll.ClockMargins GTAll.Clocks GTAll.GraphPorts GTAll.ERCenter
attribute [local instance] fullBrownianSeedMeas fullBrownianSeedDiscrete

/-- For bounded oscillating slopes the moving residual target and the old macroscopic target agree uniformly across every integer budget. -/
theorem original_residual_gap_all_budgets_at_bounded_slope (c C q β κ : ℝ) (cp : 0<c) (qp : 0<q)
    (βp : 0<β) (βq : β<q) (βhalf : β<1/2) (κp : 0<κ) (κq : κ<q)
    (target : ℕ → ℕ) (tol : ℕ → ℝ) (j : ∀ n,Fin n → ℕ) (graph : ∀ n,listGraphical (j n)) (d : ℕ → ℝ)
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (dg : Tendsto d atTop atTop)
    (degrees : ∀ᶠ n in atTop,(∀ i,0<j n i) ∧ mean (fun i => (j n i:ℝ))=d n ∧ ∀ i,|(j n i:ℝ)-d n|≤C*sqrt (d n))
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n ∧ q≤(ν n).real {2})
    (precision : Tendsto (fun n : ℕ => (n:ℝ)*(tol n)^2/(d n)^2) atTop atTop)
    (room : ∀ᶠ n : ℕ in atTop,0<tol n ∧ ⌈κ*n⌉₊≤target n ∧
      target n≤⌈(n:ℝ)-n*binomialDeficiency (j n) β (ν n)-n*tol n⌉₊)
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
    let g n := thresholdCDF (ν n)
    let U (n : ℕ) := brownianSeedUnit n (K (j n) (d n) (g n))
    ∀ H,(∀ᶠ n in atTop,|b (j n) (d n) (g n)*U n|≤H) → ∀ ε>0,∀ᶠ n : ℕ in atTop,
      ∀ a : Fin (n+1),|listIgnitionProbability (j n) (graph n) (ν n) (target n) a-
        listIgnitionProbability (j n) (graph n) (ν n) ⌈κ*n⌉₊ a|<ε := by
  classical
  intro g U H bound
  let A n := K (j n) (d n) (g n)
  let F (n t : ℕ) := listIgnitionProbability (j n) (graph n) (ν n) t
  have mono (n t : ℕ) : Monotone (F n t) := by
    let Gr := DegreeGraphs (fun e => (listPortIndex (j n) (graph n) e).1)
    letI : Fintype Gr := Fintype.ofFinite _
    letI : Nonempty Gr := (list_port_graphs_exact (j n) (graph n)).2
    letI : MeasurableSpace Gr := ⊤
    letI : DiscreteMeasurableSpace Gr := ⟨fun _ => trivial⟩
    exact prescribed_ignition_monotone (j n) (fun _ => ν n) (listPortIndex (j n) (graph n)) _
  have range (n t : ℕ) (a : Fin (n+1)) : F n t a≤1 := by
    dsimp only [F,listIgnitionProbability,prescribedIgnition]
    exact measureReal_le_one
  have close := original_residual_gap_on_bounded_heights c C q β κ cp qp βp βq βhalf κp κq target tol
     j graph d ν dg degrees atoms precision room sparse H bound
  apply all_budgets_from_one_high_test U (fun n => F n ⌈κ*n⌉₊) (fun n => F n (target n)) (fun n => mono n _) (fun n => mono n _)
    (fun n => range n _) (fun n => range n _) close
  intro ε ep
  have βu : β<1 := βhalf.trans (by norm_num)
  obtain ⟨lo,_,_,lp,_,_,model⟩ := true_prescribed_maximizer c C q β qp βp βq βu
  have coef : ∀ᶠ n in atTop,lo*(d n)^2≤A n ∧ A n≤4*(d n)^2 := by
    filter_upwards [dg.eventually model,degrees,atoms,eventually_gt_atTop (0:ℕ)] with n test row atom nz
    have v := test n nz (j n) row.1 row.2.1 row.2.2 (ν n) atom.1 atom.2.1 atom.2.2
    exact ⟨v.1,v.2.1⟩
  have scales := brownian_scales lp dg sparse coef
  have grow : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := tendsto_atTop_mono
    (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have large := (brownian_heights_from_motion P B bm paths law gauss future (fun n : ℕ => (n:ℝ)+1) (fun _ => H) H).2 grow (.of_forall (fun _ => le_rfl))
  have ep2 := half_pos ep
  obtain ⟨k,high⟩ := (large.eventually (lt_mem_nhds (sub_lt_self (1:ℝ) ep2))).exists
  let y := 2*((k:ℝ)+1)
  have yp : 0<y := by dsimp only [y]; positivity
  let a n := brownianTestBudget n (U n) y
  have height := (brownian_rounded_height U scales.1 scales.2.1 y yp).2
  have test := original_graph_brownian_height_tests c C q β κ cp qp βp βq βhalf κp κq j graph d ν dg a
    degrees atoms sparse P B bm paths law gauss future blocks joint y H yp height bound (ε/2) ep2
  refine ⟨y+1,?_⟩
  filter_upwards [height.eventually (gt_mem_nhds (lt_add_one y)),scales.1.eventually_gt_atTop 0,test] with n near up paid
  refine ⟨a n,((div_lt_iff₀ up).mp near).le,?_⟩
  have key : y/2=(k:ℝ)+1 := by dsimp only [y]; ring
  have lower := paid.1
  rw [key] at lower
  change 1-ε<F n ⌈κ*n⌉₊ (a n)
  change parabolicSurvival P B ((k:ℝ)+1) H-ε/2≤F n ⌈κ*n⌉₊ (a n) at lower
  linarith only [lower,high]
end GTAll.Prescribed
