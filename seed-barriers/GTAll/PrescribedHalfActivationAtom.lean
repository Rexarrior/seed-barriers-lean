import GTAll.PrescribedBrownianWindow
import GTAll.PrescribedGaussianDegreeList
namespace GTAll.Prescribed
open Filter Topology Real Set Finset MeasureTheory ProbabilityTheory GTAll.ERCenter GTAll.GaussianLimit

/-- The original liminf condition yields one common positive margin
above half activation, independently of all later populations. -/
theorem half_target_margin_of_liminf (ν : ℕ → Measure ℕ)
    (gap : (1/2:ℝ)<liminf (fun n => (ν n).real {2}) atTop) :
    ∃ q : ℝ,1/2<q ∧ ∀ᶠ n in atTop,q≤(ν n).real {2} := by
  obtain ⟨q,qp,ql⟩ := exists_between gap
  have low : atTop.IsBoundedUnder (· ≥ ·) (fun n => (ν n).real {2}) :=
    isBoundedUnder_of_eventually_ge (.of_forall fun _ => measureReal_nonneg)
  exact ⟨q,qp,(eventually_lt_of_lt_liminf ql low).mono fun _ h => h.le⟩

theorem half_activation_gaussian_from_threshold_two (c C β : ℝ) (cp : 0<c)
    (βp : 0<β) (βhalf : β<1/2)
    (j : ∀ n,Fin n → ℕ) (graph : ∀ n,listGraphical (j n)) (d : ℕ → ℝ)
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (dg : Tendsto d atTop atTop)
    (degrees : ∀ᶠ n in atTop,(∀ i,0<j n i) ∧ mean (fun i => (j n i:ℝ))=d n ∧ ∀ i,|(j n i:ℝ)-d n|≤C*sqrt (d n))
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n )
    (gap : (1/2:ℝ)<liminf (fun n => (ν n).real {2}) atTop) :
    let F n := response (j n) (d n) (thresholdCDF (ν n))
    let B n := b (j n) (d n) (thresholdCDF (ν n))
    let A n := K (j n) (d n) (thresholdCDF (ν n))
    let α n := sSup (GTAll.barrier (F n) '' Icc 0 β)
    let w (n : ℕ) := sqrt (n*(B n/A n))
    (∀ᶠ n in atTop,0<B n) → Tendsto (fun n : ℕ => n*(B n)^3/A n) atTop atTop →
    ∀ ε>0,∀ᶠ n in atTop,∀ a : Fin (n+1),
      |listIgnitionProbability (j n) (graph n) (ν n) ⌈(1/2:ℝ)*n⌉₊ a - standardCDF (((a.val:ℝ)-n*α n)/w n)|<ε := by
  obtain ⟨q,qp,paid⟩ := half_target_margin_of_liminf ν gap
  have restored := (atoms.and paid).mono fun n h => And.intro h.1.1 (And.intro h.1.2 h.2)
  exact gaussian_window_for_graphical_degree_lists c C q β (1/2) cp ((by norm_num : (0:ℝ)<1/2).trans qp) βp (βhalf.trans qp) βhalf (by norm_num) qp
    j graph d ν dg degrees restored

theorem half_activation_brownian_from_threshold_two (c C β : ℝ) (cp : 0<c)
    (βp : 0<β) (βhalf : β<1/2)
    (j : ∀ n,Fin n → ℕ) (graph : ∀ n,listGraphical (j n)) (d : ℕ → ℝ)
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (dg : Tendsto d atTop atTop)
    (a : ∀ n,Fin (n+1)) (degrees : ∀ᶠ n in atTop,(∀ i,0<j n i) ∧ mean (fun i => (j n i:ℝ))=d n ∧
      ∀ i,|(j n i:ℝ)-d n|≤C*sqrt (d n))
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n )
    (gap : (1/2:ℝ)<liminf (fun n => (ν n).real {2}) atTop)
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
  obtain ⟨q,qp,paid⟩ := half_target_margin_of_liminf ν gap
  have restored := (atoms.and paid).mono fun n h => And.intro h.1.1 (And.intro h.1.2 h.2)
  exact brownian_window_for_graphical_degree_lists c C q β (1/2) cp ((by norm_num : (0:ℝ)<1/2).trans qp) βp (βhalf.trans qp) βhalf (by norm_num) qp
    j graph d ν dg a degrees restored sparse P B bm paths law gauss future blocks joint

end GTAll.Prescribed
