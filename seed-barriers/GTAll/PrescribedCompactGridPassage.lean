import GTAll.PrescribedCompactMinimumMesh
import GTAll.PrescribedBrownianCutMinimum
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
namespace GTAll.Prescribed
open Set Filter Topology MeasureTheory GTAll.Path

/-- Uniformly spaced finite minima converge along every diverging sequence
of resolutions on a continuous path. -/
theorem compact_grid_minimum_limit (f : ℝ → ℝ) {R : ℝ} (rp : 0<R) (cont : ContinuousOn f (Icc 0 R))
    (N : ℕ → ℕ) (grow : Tendsto N atTop atTop) :
    Tendsto (fun k => sInf (range (fun i : Fin (N k+1) => f (i.val*(R/N k))))) atTop
      (𝓝 (sInf (f '' Icc 0 R))) := by
  have mesh := (tendsto_const_div_atTop_nhds_zero_nat R).comp grow
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  obtain ⟨δ,dp,modulus⟩ := Metric.uniformContinuousOn_iff_le.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous cont) (ε/2) (half_pos ep)
  filter_upwards [grow.eventually_gt_atTop 0,mesh.eventually (gt_mem_nhds dp)] with k kp small
  have est := compact_minimum_vs_uniform_mesh f rp kp (fun s hs t ht diff => by
    have m := modulus t ht s hs (show dist t s≤δ from (by simpa only [Real.dist_eq] using diff.trans small.le))
    simpa only [Real.dist_eq] using m)
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [est.1,est.2,ep]

/-- On an almost surely continuous law whose compact minimum avoids zero,
crossing a shrinking wall on any diverging deterministic mesh converges to
strict positivity of the continuum minimum. -/
theorem compact_grid_persistence_limit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : Ω → ℝ → ℝ) (coord : ∀ t,Measurable (fun ω => f ω t))
    {R : ℝ} (rp : 0<R) (paths : ∀ᵐ ω ∂P,ContinuousOn (f ω) (Icc 0 R))
    (avoid : P {ω | sInf (f ω '' Icc 0 R)=0}=0)
    (N : ℕ → ℕ) (grow : Tendsto N atTop atTop) (wall : ℕ → ℝ) (zero : Tendsto wall atTop (𝓝 0)) :
    Tendsto (fun k => P.real {ω | ∀ i : Fin (N k+1),wall k<f ω (i.val*(R/N k))})
      atTop (𝓝 (P.real {ω | 0<sInf (f ω '' Icc 0 R)})) := by
  classical
  let v (ω : Ω) := ⨅ q : ℕ×ℕ,f ω (mesh rp.le q.1 q.2).val
  have vm : Measurable v := Measurable.iInf (fun _ => coord _)
  let E (k : ℕ) := {ω | ∀ i : Fin (N k+1),wall k<f ω (i.val*(R/N k))}
  let A := {ω | 0<v ω}
  have Em (k) : MeasurableSet (E k) := by
    simp only [E,setOf_forall]
    exact MeasurableSet.iInter (fun i => measurableSet_lt measurable_const (coord _))
  have Am : MeasurableSet A := measurableSet_lt measurable_const vm
  have repr : ∀ᵐ ω ∂P,v ω=sInf (f ω '' Icc 0 R) := by
    filter_upwards [paths] with ω c
    simpa only [v,zero_add] using (shifted_minimum_from_countable_mesh rp.le (f ω) c 0).symm
  have no : ∀ᵐ ω ∂P,sInf (f ω '' Icc 0 R)≠0 := by rw [ae_iff]; simpa only [not_not] using avoid
  have identity : A=ᵐ[P] {ω | 0<sInf (f ω '' Icc 0 R)} := repr.mono fun ω eq => propext (by change (0<v ω) ↔ (0<sInf (f ω '' Icc 0 R)); rw [eq])
  rw [←measureReal_congr identity,←integral_indicator_one Am]
  change Tendsto (fun k => P.real (E k)) _ _
  simp_rw [←integral_indicator_one (Em _)]
  change Tendsto (fun k => ∫ ω,(E k).indicator (fun _ => (1:ℝ)) ω ∂P) atTop (𝓝 (∫ ω,A.indicator (fun _ => (1:ℝ)) ω ∂P))
  apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    (fun k => (measurable_const.indicator (Em k)).aestronglyMeasurable) (integrable_const _)
    (fun k => Eventually.of_forall (fun ω => by by_cases hh : ω∈E k <;> simp [Set.indicator,hh]))
  filter_upwards [paths,repr,no] with ω c eq nz
  let m k := sInf (range (fun i : Fin (N k+1) => f ω (i.val*(R/N k))))
  have lim := compact_grid_minimum_limit (f ω) rp c N grow
  have test (k : ℕ) : ω∈E k ↔ wall k<m k := by
    obtain ⟨i,_,best⟩ := Finset.univ.exists_min_image (fun i : Fin (N k+1) => f ω (i.val*(R/N k))) Finset.univ_nonempty
    have least : IsLeast (range (fun i : Fin (N k+1) => f ω (i.val*(R/N k)))) (f ω (i.val*(R/N k))) :=
      ⟨⟨i,rfl⟩,fun _ ⟨j,e⟩ => e ▸ best j (Finset.mem_univ j)⟩
    change (∀ j : Fin (N k+1),wall k<f ω (j.val*(R/N k))) ↔ _
    rw [show m k=_ from least.csInf_eq]
    exact ⟨fun all => all i,fun h j => h.trans_le (best j (Finset.mem_univ j))⟩
  apply Filter.Tendsto.congr' (f₁:=fun _ => A.indicator (fun _ => (1:ℝ)) ω) _ tendsto_const_nhds
  rcases lt_or_gt_of_ne nz with neg|pos
  · filter_upwards [lim.eventually_lt zero neg] with k h
    have out : ω∉E k := mt (test k).mp (not_lt.mpr h.le)
    have na : ω∉A := by change ¬0<v ω; rw [eq]; exact not_lt.mpr neg.le
    simp [out,na]
  · filter_upwards [zero.eventually_lt lim pos] with k h
    have inside := (test k).mpr h
    have yes : ω∈A := by change 0<v ω; rwa [eq]
    simp [inside,yes]
end GTAll.Prescribed
