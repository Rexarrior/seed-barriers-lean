import GTAll.PrescribedBrownianWindow
import GTAll.PrescribedSequentialUniformRoundedCuts
import GTAll.PrescribedSequentialPositiveHeight
import GTAll.PrescribedBrownianProfileCDF
namespace GTAll.Prescribed
open Set Filter Topology Real MeasureTheory ProbabilityTheory GTAll.Clocks GTAll.ClockMargins GTAll.GraphPorts GTAll.ERCenter
attribute [local instance] fullBrownianSeedMeas fullBrownianSeedDiscrete

/-- The sequential approximation simultaneously over the entire physical
budget grid on every graphical-list sequence with finite limiting slope.
Both the limiting drift and the prelimit target use the actual list. -/
theorem original_sequential_uniform_finite_slope (c C q β κ : ℝ) (cp : 0<c) (qp : 0<q)
    (βp : 0<β) (βq : β<q) (βhalf : β<1/2) (κp : 0<κ) (κq : κ<q)
    (j : ∀ n,Fin n → ℕ) (graph : ∀ n,listGraphical (j n)) (d : ℕ → ℝ)
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (dg : Tendsto d atTop atTop)
    (degrees : ∀ᶠ n in atTop,(∀ i,0<j n i) ∧ mean (fun i => (j n i:ℝ))=d n ∧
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
        (fun z (i : Fin m) => ∑ k : Fin m, (if k ≤ i then z k else 0))) (ℓ : ℝ) :
    let A n := K (j n) (d n) (thresholdCDF (ν n))
    let D n := b (j n) (d n) (thresholdCDF (ν n))
    let U (n : ℕ) := brownianSeedUnit n (A n)
    let α n := sSup (GTAll.barrier (response (j n) (d n) (thresholdCDF (ν n))) '' Icc 0 β)
    let l n := D n*U n
    Tendsto l atTop (𝓝 ℓ) → ∀ ε>0,∀ᶠ n : ℕ in atTop,∀ a : Fin (n+1),
      |listIgnitionProbability (j n) (graph n) (ν n) ⌈κ*n⌉₊ a -
        parabolicSurvival P B (((a.val:ℝ)-n*α n)/U n+(max (l n) 0)^2/2) (l n)|<ε := by
  classical
  intro A D U α l slope
  let F n := listIgnitionProbability (j n) (graph n) (ν n) ⌈κ*n⌉₊
  let y (n : ℕ) (k : Fin (n+1)) := ((k.val:ℝ)-n*α n)/U n+(max (l n) 0)^2/2
  let G n (k : Fin (n+1)) := if 0<U n then parabolicSurvival P B (y n k) (l n) else 0
  let profile (b : ℝ) := original_brownian_profile_cdf P B bm paths law gauss future blocks b
  have monotone (n : ℕ) : Monotone (F n) := by
    let Gr := DegreeGraphs (fun e => (listPortIndex (j n) (graph n) e).1)
    letI : Fintype Gr := Fintype.ofFinite _
    letI : Nonempty Gr := (list_port_graphs_exact (j n) (graph n)).2
    letI : MeasurableSpace Gr := ⊤
    letI : DiscreteMeasurableSpace Gr := ⟨fun _ => trivial⟩
    exact prescribed_ignition_monotone (j n) (fun _ => ν n) (listPortIndex (j n) (graph n)) _
  have rangeF n k : F n k∈Icc 0 1 := by
    dsimp only [F,listIgnitionProbability,prescribedIgnition]
    exact ⟨measureReal_nonneg,measureReal_le_one⟩
  have monotG (n : ℕ) : Monotone (G n) := by
    intro i j ij
    by_cases up : 0<U n
    · simp only [G,if_pos up]
      apply (profile (l n)).2.1
      exact add_le_add_right (div_le_div_of_nonneg_right (sub_le_sub_right (Nat.cast_le.mpr ij) _) up.le) _
    · simp only [G,if_neg up,le_refl]
  have rangeG n k : G n k∈Icc 0 1 := by
    dsimp only [G]
    split
    · exact (profile _).2.2.1 _
    · exact ⟨le_rfl,zero_le_one⟩
  have βu : β<1 := βhalf.trans (by norm_num)
  obtain ⟨lo,_,_,lp,_,_,model⟩ := true_prescribed_maximizer c C q β qp βp βq βu
  have coef : ∀ᶠ n : ℕ in atTop,lo*(d n)^2≤A n ∧ A n≤4*(d n)^2 := by
    filter_upwards [dg.eventually model,degrees,atoms,eventually_gt_atTop (0:ℕ)] with n m dd aa nz
    have out := m n nz (j n) dd.1 dd.2.1 dd.2.2 (ν n) aa.1 aa.2.1 aa.2.2
    exact ⟨out.1,out.2.1⟩
  have sc := brownian_scales lp dg sparse coef
  have up : ∀ᶠ n in atTop,0<U n := sc.1.eventually_gt_atTop 0
  let H := |ℓ|+1
  have cap : ∀ᶠ n in atTop,|l n|≤H := (slope.abs.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ h => h.le
  have disp := original_bounded_slope_center_error c C q β qp βp βq βu j d ν dg sparse degrees atoms H cap
  have atZero : Tendsto (fun n => F n 0) atTop (𝓝 0) :=
    ((brownian_window_for_graphical_degree_lists c C q β κ cp qp βp βq βhalf κp κq j graph d ν dg (fun _ => 0) degrees atoms
      sparse P B bm paths law gauss future blocks joint).2 H cap).1 (by simp)
  have zeroHeight : Tendsto (fun n => y n 0) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    filter_upwards [disp ε ep] with n paid
    simpa only [Real.dist_eq,sub_zero,y,Fin.val_zero,Nat.cast_zero,zero_div] using paid 0
  have profileZero : Tendsto (fun n => G n 0) atTop (𝓝 0) :=
    ((brownian_heights_from_motion P B bm paths law gauss future (fun n => y n 0) l (-H)).1 zeroHeight
      (cap.mono fun _ h => (abs_le.mp h).1)).congr' (up.mono fun n pn => (if_pos pn).symm)
  have below (x : ℝ) (neg : x≤0) : parabolicSurvival P B x ℓ=0 := if_neg (not_lt.mpr neg)
  have cuts (x : ℝ) (xp : 0<x) :
      Tendsto (fun n => F n (brownianTestBudget n (U n) x)) atTop (𝓝 (parabolicSurvival P B x ℓ)) ∧
      Tendsto (fun n => G n (brownianTestBudget n (U n) x)) atTop (𝓝 (parabolicSurvival P B x ℓ)) := by
    let a n := brownianTestBudget n (U n) x
    have height := (brownian_rounded_height U sc.1 sc.2.1 x xp).2
    have graphLaw := ((brownian_window_for_graphical_degree_lists c C q β κ cp qp βp βq βhalf κp κq j graph d ν dg a degrees atoms
      sparse P B bm paths law gauss future blocks joint).1 x ℓ xp slope height).1
    have absDiff := original_sequential_cut_at_positive_height c C q β κ cp qp βp βq βhalf κp κq j graph d ν dg a degrees atoms
      sparse P B bm paths law gauss future blocks joint x ℓ xp height slope
    have diff : Tendsto (fun n => F n (a n)-parabolicSurvival P B (y n (a n)) (l n)) atTop (𝓝 0) := (tendsto_zero_iff_abs_tendsto_zero _).mpr absDiff
    have value : Tendsto (fun n => parabolicSurvival P B (y n (a n)) (l n)) atTop (𝓝 (parabolicSurvival P B x ℓ)) := by
      change Tendsto (fun n => F n (a n)) atTop (𝓝 (parabolicSurvival P B x ℓ)) at graphLaw
      have subtract := graphLaw.sub diff
      simpa only [sub_sub_cancel,sub_zero] using subtract
    exact And.intro graphLaw (value.congr' (up.mono fun n pn => (show G n (a n)=_ from if_pos pn).symm))
  have uniform := uniform_agreement_on_rounded_height_tests U up F G monotone monotG rangeF rangeG
    (fun x => parabolicSurvival P B x ℓ) (profile ℓ).1 (profile ℓ).2.1 (profile ℓ).2.2.1
    (profile ℓ).2.2.2.1 (profile ℓ).2.2.2.2 below ⟨atZero,profileZero⟩ cuts
  intro ε ep
  filter_upwards [uniform ε ep,up] with n h pn
  simpa only [G,if_pos pn] using h
end GTAll.Prescribed
