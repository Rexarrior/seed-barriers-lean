import GTAll.PrescribedSequentialNearFull
import GTAll.PrescribedRegularListRows
namespace GTAll.Prescribed
open Set Finset Filter Topology Real MeasureTheory ProbabilityTheory GTAll.GaussianLimit GTAll.ERCenter
/-- Sequential approximation, uniformly over all exact seed budgets,
for the event of activating every vertex of the regular simple graph. -/
theorem sequential_full_activation_on_regular_lists (c q β : ℝ) (cp : 0<c) (qp : 0<q)
    (βp : 0<β) (βq : β<q) (βhalf : β<1/2) (ε₀ : ℝ) (ep : 0<ε₀) (eu : ε₀<1)
    (D : ℕ → ℕ) (graph : ∀ n,listGraphical (fun _ : Fin n => D n))
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (dg : Tendsto (fun n => (D n:ℝ)) atTop atTop)
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/(D n:ℝ))/(D n:ℝ) ∧ q≤(ν n).real {2})
    (tail : Tendsto (fun n : ℕ => n*(ν n).real (Ioi ⌊(1-ε₀)*(D n:ℝ)⌋₊)) atTop (𝓝 0))
    (loss : Tendsto (fun n => binomialDeficiency (fun _ : Fin n => D n) β (ν n)) atTop (𝓝 0))
    (sparse : Tendsto (fun n : ℕ => (D n:ℝ)^4/n) atTop (𝓝 0))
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
    let r (n : ℕ) : WindowPopulation n := ⟨(fun _ : Fin n => D n),graph n,(D n:ℝ),⟨ν n,inferInstance⟩⟩
    (∀ᶠ n in atTop,L≤(r n).slope) →
    Tendsto (fun n => univ.sup' univ_nonempty (populationResidualBudgetError (r n) β n P B)) atTop (𝓝 0) := by
  classical
  intro row lower
  let j (n : ℕ) (_ : Fin n) := D n
  let d n := (D n:ℝ)
  let e (n : ℕ) := (D n:ℝ)⁻¹
  let r (n : ℕ) := (n:ℝ)*binomialDeficiency (j n) β (ν n)+n*e n
  let t (n : ℕ) := ⌈(n:ℝ)-r n⌉₊
  obtain ⟨pos,vanish,paid,rn,small,d2⟩ := regular_full_allowance D ν β dg sparse loss
  have model := sequential_near_full_activation c 0 q β cp qp βp βq βhalf j graph d ν dg (regular_list_rows D dg) atoms sparse
    e pos vanish paid loss P B bm paths law gauss future blocks joint L lower
  have diff := regular_full_near_full_uniform D graph ν r ε₀ ep eu dg d2 rn small tail
  apply Metric.tendsto_nhds.mpr
  intro ε positive
  filter_upwards [model.eventually (gt_mem_nhds (half_pos positive)),diff (ε/2) (half_pos positive)] with n near gap
  have nn := (abs_nonneg _).trans (le_sup' (populationResidualBudgetError (row n) β n P B) (mem_univ 0))
  rw [Real.dist_eq,sub_zero,abs_of_nonneg nn]
  apply (sup'_lt_iff univ_nonempty).mpr
  intro a _
  have bound := (le_sup' (populationResidualBudgetError (row n) β (t n) P B) (mem_univ a)).trans_lt near
  exact (abs_sub_le _ (listIgnitionProbability (j n) (graph n) (ν n) (t n) a) _).trans_lt
    ((add_lt_add (gap a) bound).trans_eq (add_halves ε))
end GTAll.Prescribed
