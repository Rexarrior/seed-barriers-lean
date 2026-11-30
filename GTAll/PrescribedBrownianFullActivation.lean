import GTAll.PrescribedBrownianNearFull
import GTAll.PrescribedRegularListRows
namespace GTAll.Prescribed
open Set Finset Filter Topology Real MeasureTheory ProbabilityTheory GTAll.GaussianLimit GTAll.ERCenter
/-- Brownian window at full activation on the actual regular graph,
at positive finite height and at both extreme heights. -/
theorem brownian_full_activation_on_regular_lists (c q β : ℝ) (cp : 0<c) (qp : 0<q)
    (βp : 0<β) (βq : β<q) (βhalf : β<1/2) (ε₀ : ℝ) (ep : 0<ε₀) (eu : ε₀<1)
    (D : ℕ → ℕ) (graph : ∀ n,listGraphical (fun _ : Fin n => D n))
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (dg : Tendsto (fun n => (D n:ℝ)) atTop atTop)
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/(D n:ℝ))/(D n:ℝ) ∧ q≤(ν n).real {2})
    (tail : Tendsto (fun n : ℕ => n*(ν n).real (Ioi ⌊(1-ε₀)*(D n:ℝ)⌋₊)) atTop (𝓝 0))
    (loss : Tendsto (fun n => binomialDeficiency (fun _ : Fin n => D n) β (ν n)) atTop (𝓝 0))
    (sparse : Tendsto (fun n : ℕ => (D n:ℝ)^4/n) atTop (𝓝 0))
    (a : ∀ n,Fin (n+1))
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
    let A n := K (fun _ : Fin n => D n) (D n:ℝ) (thresholdCDF (ν n))
    let b' n := b (fun _ : Fin n => D n) (D n:ℝ) (thresholdCDF (ν n))
    let U (n : ℕ) := brownianSeedUnit n (A n)
    let height (n : ℕ) := ((a n).val:ℝ)/U n
    let slope n := b' n*U n
    let f n := listIgnitionProbability (fun _ : Fin n => D n) (graph n) (ν n) n (a n)
    (∀ x ℓ : ℝ,0<x → Tendsto slope atTop (𝓝 ℓ) → Tendsto height atTop (𝓝 x) →
      Tendsto f atTop (𝓝 (parabolicSurvival P B x ℓ)) ∧ parabolicSurvival P B x ℓ∈Set.Ioo 0 1) ∧
    (∀ H : ℝ,(∀ᶠ n : ℕ in atTop,|slope n|≤H) →
      (Tendsto height atTop (𝓝 0) → Tendsto f atTop (𝓝 0)) ∧
      (Tendsto height atTop atTop → Tendsto f atTop (𝓝 1))) := by
  intro A b' U height slope f
  let j (n : ℕ) (_ : Fin n) := D n
  let d n := (D n:ℝ)
  let e (n : ℕ) := (D n:ℝ)⁻¹
  let r (n : ℕ) := (n:ℝ)*binomialDeficiency (j n) β (ν n)+n*e n
  let old n := listIgnitionProbability (j n) (graph n) (ν n) ⌈(n:ℝ)-r n⌉₊ (a n)
  obtain ⟨pos,vanish,paid,rn,small,d2⟩ := regular_full_allowance D ν β dg sparse loss
  have model := brownian_near_full_activation c 0 q β cp qp βp βq βhalf e j graph d ν dg a (regular_list_rows D dg) atoms sparse
    paid pos vanish loss P B bm paths law gauss future blocks joint
  have gap := regular_full_near_full_uniform D graph ν r ε₀ ep eu dg d2 rn small tail
  have close : Tendsto (fun n => dist (old n) (f n)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε zp
    filter_upwards [gap ε zp] with n good
    rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg,dist_comm,Real.dist_eq]
    exact good (a n)
  constructor
  · intro x ℓ xp sl ht
    have h := model.1 x ℓ xp sl ht
    exact ⟨h.1.congr_dist close,h.2⟩
  · intro H hg
    have h := model.2 H hg
    exact ⟨fun low => (h.1 low).congr_dist close,fun high => (h.2 high).congr_dist close⟩
end GTAll.Prescribed
