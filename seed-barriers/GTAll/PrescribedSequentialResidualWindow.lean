import GTAll.PrescribedResidualTestsPaste
import GTAll.PrescribedSequentialResidualDivergence
import GTAll.PrescribedSequentialResidualFinite
import GTAll.PrescribedSequentialFiniteSlope
import GTAll.PrescribedSequentialDivergingGraph
import GTAll.PrescribedFiniteSlopeFillerModel
import GTAll.PrescribedRegularDivergingModel
namespace GTAll.Prescribed
open Set Filter Topology Real Finset MeasureTheory ProbabilityTheory GTAll.ERCenter

/-- The error in the printed moving profile for the actual original row. -/
noncomputable def populationResidualBudgetError {n : ℕ} (r : WindowPopulation n) (β : ℝ) (target : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (B : ℝ → Ω → ℝ) (a : Fin (n+1)) : ℝ :=
  let g := thresholdCDF (r.law:Measure ℕ)
  let U := brownianSeedUnit n (K r.degree r.d g)
  let α := sSup (GTAll.barrier (response r.degree r.d g) '' Icc 0 β)
  |listIgnitionProbability r.degree r.graphic r.law target a -
    parabolicSurvival P B (((a.val:ℝ)-n*α)/U+(max r.slope 0)^2/2) r.slope|

private theorem uniform_residual_budget_error (E : ∀ n : ℕ,Fin (n+1) → ℝ) (pos : ∀ n a,0≤E n a)
    (cuts : ∀ ε>0,∀ᶠ n in atTop,∀ a,E n a<ε) :
    Tendsto (fun n => univ.sup' univ_nonempty (E n)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  filter_upwards [cuts ε ep] with n good
  have nonnegative := (pos n 0).trans (le_sup' (E n) (mem_univ 0))
  rw [Real.dist_eq,sub_zero,abs_of_nonneg nonnegative]
  exact (sup'_lt_iff univ_nonempty).mpr fun a _ => good a

/-- Sequential approximation on the full original triangular array: the
signed slope may oscillate, with only the printed eventual lower bound.
The supremum ranges over every legal integer seed budget. -/
theorem sequential_window_at_original_residual_targets (c C q β κ : ℝ) (cp : 0<c) (qp : 0<q)
    (βp : 0<β) (βq : β<q) (βhalf : β<1/2) (κp : 0<κ) (κq : κ<q)
    (j : ∀ n,Fin n → ℕ) (graph : ∀ n,listGraphical (j n)) (d : ℕ → ℝ)
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (dg : Tendsto d atTop atTop)
    (degrees : ∀ᶠ n in atTop,(∀ i,0<j n i) ∧ mean (fun i => (j n i:ℝ))=d n ∧ ∀ i,|(j n i:ℝ)-d n|≤C*sqrt (d n))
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
        (fun z (i : Fin m) => ∑ k : Fin m, (if k ≤ i then z k else 0))) (L : ℝ) :
    let r (n : ℕ) : WindowPopulation n := ⟨j n,graph n,d n,⟨ν n,inferInstance⟩⟩
    (∀ᶠ n in atTop,L≤(r n).slope) →
    Tendsto (fun n => univ.sup' univ_nonempty (populationResidualBudgetError (r n) β (target n) P B)) atTop (𝓝 0) := by
  classical
  intro r lower
  let E (n : ℕ) (x : WindowPopulation n) := univ.sup' univ_nonempty (populationResidualBudgetError x β (target n) P B)
  have rv : ∀ᶠ n in atTop,(r n).valid c C q :=
    (degrees.and atoms).mono fun _ v => ⟨v.1.1,v.1.2.1,v.1.2.2,v.2⟩
  have q1 := threshold_two_floor_below_one c q d dg ν (atoms.mono fun _ h => h.2)
  have transfer (φ : ℕ → ℕ) (inc : StrictMono φ) (F : Filter ℝ)
      (retained : Tendsto (fun i => (r (φ i)).slope) atTop F)
      (filler : ∃ D : ℝ,∃ f : (∀ n,WindowPopulation n),Tendsto (fun n => (f n).d) atTop atTop ∧
        Tendsto (fun n : ℕ => (f n).d^4/n) atTop (𝓝 0) ∧ (∀ᶠ n in atTop,(f n).valid c D q) ∧ Tendsto (fun n => (f n).slope) atTop F)
      (window : ∀ (D : ℝ) (p : ∀ n,WindowPopulation n),Tendsto (fun n => (p n).d) atTop atTop →
        Tendsto (fun n : ℕ => (p n).d^4/n) atTop (𝓝 0) → (∀ᶠ n in atTop,(p n).valid c D q) →
        Tendsto (fun n => (p n).slope) atTop F →
        ∀ (v : ℕ → ℕ) (e : ℕ → ℝ),Tendsto (fun n : ℕ => (n:ℝ)*(e n)^2/(p n).d^2) atTop atTop →
        (∀ᶠ n in atTop,residualTest (p n) β κ (v n) (e n)) →
        ∀ ε>0,∀ᶠ n in atTop,∀ a,populationResidualBudgetError (p n) β (v n) P B a<ε) :
      Tendsto (fun i => E (φ i) (r (φ i))) atTop (𝓝 0) := by
    obtain ⟨D,f,fg,fs,fv,fl⟩ := filler
    obtain ⟨p,keep,pg,ps,pv,pl⟩ := paste_prescribed_populations φ inc r f c C D q F dg fg sparse fs rv fv retained fl
    obtain ⟨v,e,ret,pr,rt⟩ := paste_graphical_residual_tests φ inc r p keep c (max C D) q β κ βp
      (βhalf.trans (by norm_num)) κq pg ps pv target tol paid room
    have lim := uniform_residual_budget_error (fun n => populationResidualBudgetError (p n) β (v n) P B)
      (fun _ a => abs_nonneg _) (window (max C D) p pg ps pv pl v e pr rt)
    apply (lim.comp inc.tendsto_atTop).congr
    intro i
    change univ.sup' univ_nonempty (populationResidualBudgetError (p (φ i)) β (v (φ i)) P B)=_
    rw [keep,(ret i).1]
  apply lower_bounded_sequential_error (fun n => (r n).slope) (fun n => E n (r n)) L lower
  · intro φ inc x retained
    apply transfer φ inc (𝓝 x) retained (finite_slope_population_model c q x cp q1)
    intro D p pg ps pv pl v e pr rt
    exact residual_sequential_window_at_finite_slope c D q β κ cp qp βp βq βhalf κp κq (fun n => (p n).degree) (fun n => (p n).graphic)
      (fun n => (p n).d) (fun n => ((p n).law:Measure ℕ)) pg (pv.mono fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩)
      (pv.mono fun _ h => h.2.2.2) ps v e pr rt P B bm paths law gauss future blocks joint x pl
  · intro φ inc retained
    have filler := regular_diverging_population_model c q cp qp q1
    let f (n : ℕ) : WindowPopulation n := ⟨eighthRegularList n,filler.1 n,(eighthDegree n:ℝ),
      ⟨twoThresholdPopulation c (eighthDegree n),inferInstance⟩⟩
    have fv : ∀ᶠ n in atTop,(f n).valid c 0 q :=
      (filler.2.2.2.1.and filler.2.2.2.2.1).mono fun _ h => ⟨h.1.1,h.1.2.1,h.1.2.2,h.2⟩
    apply transfer φ inc atTop retained ⟨0,f,filler.2.1,filler.2.2.1,fv,filler.2.2.2.2.2⟩
    intro D p pg _ pv pl v e pr rt
    exact residual_sequential_window_at_diverging_slope c D q β κ cp qp βp βq βhalf κp (fun n => (p n).degree) (fun n => (p n).graphic)
      (fun n => (p n).d) (fun n => ((p n).law:Measure ℕ)) pg (pv.mono fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩)
      (pv.mono fun _ h => h.2.2.2) v e pr rt P B bm (paths.mono fun _ h => h.1) law gauss future joint pl
end GTAll.Prescribed
