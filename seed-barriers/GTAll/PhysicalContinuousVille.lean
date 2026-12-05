import Mathlib.Probability.Martingale.Basic
import Mathlib.Topology.Instances.Real.Lemmas
namespace GTAll.Clocks
open MeasureTheory Finset Set Filter Topology
/-- Finite first-crossing test in the given filtration at the actual times. -/
theorem finite_physical_ville {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration NNReal m) (X : NNReal → Ω → ℝ) (mart : Martingale X F P)
    (nonneg : ∀ t w,0≤X t w) (r : NNReal) (grid : Finset NNReal) (bound : ∀ t∈grid,t≤r) (a : ℝ) :
    a*P.real {w | ∃ t∈grid,a≤X t w}≤∫ w,X r w ∂P := by
  classical
  let cross := fun t => {w | a≤X t w}
  let first := fun t => cross t \ ⋃ s ∈ grid.filter (fun s => s<t),cross s
  have mc (t) : MeasurableSet[F t] (cross t) := measurableSet_le measurable_const (mart.adapted t).measurable
  have mf (t) : MeasurableSet[F t] (first t) := (mc t).diff
    (Finset.measurableSet_biUnion _ fun s hs => F.mono (mem_filter.mp hs).2.le _ (mc s))
  have dis : Set.PairwiseDisjoint (grid:Set NNReal) first := by
    intro s hs t ht ne
    apply Set.disjoint_left.mpr
    intro w sw tw
    rcases lt_or_gt_of_ne ne with earlier|later
    · exact tw.2 (mem_iUnion₂.mpr ⟨s,mem_filter.mpr ⟨hs,earlier⟩,sw.1⟩)
    · exact sw.2 (mem_iUnion₂.mpr ⟨t,mem_filter.mpr ⟨ht,later⟩,tw.1⟩)
  have eq : {w | ∃ t∈grid,a≤X t w}=⋃ t∈grid,first t := by
    ext w
    constructor
    · rintro ⟨s,sg,crossed⟩
      let hits := grid.filter (fun t => a≤X t w)
      have hn : hits.Nonempty := ⟨s,mem_filter.mpr ⟨sg,crossed⟩⟩
      let t := hits.min' hn
      have tm := mem_filter.mp (hits.min'_mem hn)
      refine mem_iUnion₂.mpr ⟨t,tm.1,tm.2,?_⟩
      intro earlier
      obtain ⟨v,hv,hit⟩ := mem_iUnion₂.mp earlier
      exact (not_lt_of_ge (hits.min'_le _ (mem_filter.mpr ⟨(mem_filter.mp hv).1,hit⟩))) (mem_filter.mp hv).2
    · intro mem
      obtain ⟨s,sg,hs⟩ := mem_iUnion₂.mp mem
      exact ⟨s,sg,hs.1⟩
  have each (s) (hs : s∈grid) : a*P.real (first s)≤∫ w in first s,X r w ∂P := by
    rw [←mart.setIntegral_eq (bound s hs) (mf s)]
    have low := setIntegral_mono_on (integrable_const (μ:=P) a).integrableOn (mart.integrable s).integrableOn
      (F.le s _ (mf s)) (fun w (mem : w∈first s) => mem.1)
    simpa only [setIntegral_const,smul_eq_mul,mul_comm a] using low
  rw [eq,measureReal_biUnion_finset dis (fun s _ => F.le s _ (mf s)),mul_sum]
  apply (sum_le_sum each).trans
  rw [←integral_finset_biUnion grid (fun i _ => F.le i _ (mf i)) dis (fun _ _ => (mart.integrable r).integrableOn)]
  exact setIntegral_le_integral (mart.integrable r) (.of_forall (nonneg r))

theorem countable_physical_ville {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration NNReal m) (X : NNReal → Ω → ℝ) (mart : Martingale X F P)
    (nonneg : ∀ t w,0≤X t w) (r : NNReal) (t : ℕ → NNReal) (cap : ∀ i,t i≤r) (a : ℝ) :
    a*P.real {w | ∃ i,a≤X (t i) w}≤∫ w,X r w ∂P := by
  let E := fun i => {w | a≤X (t i) w}
  have conv := @tendsto_measure_iUnion_accumulate Ω ℕ _ _ m P E
  have cr := (ENNReal.tendsto_toReal (measure_ne_top P _)).comp conv
  have eq : {w | ∃ i,a≤X (t i) w}=⋃ i,E i := by ext;simp [E]
  rw [eq]
  apply le_of_tendsto' (cr.const_mul a)
  intro i
  let grid := (range (i+1)).image t
  have same : Accumulate E i={w | ∃ v∈grid,a≤X v w} := by
    ext w
    simp [Accumulate,grid,E,Nat.lt_succ_iff]
  rw [Function.comp_apply,same]
  exact finite_physical_ville P F X mart nonneg r grid
    (fun s hs => by obtain ⟨j,_,rfl⟩ := mem_image.mp hs;exact cap j) a
end GTAll.Clocks
