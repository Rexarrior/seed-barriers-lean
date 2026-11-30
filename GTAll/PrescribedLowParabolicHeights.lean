import GTAll.PrescribedGlobalSurvival
namespace GTAll.Prescribed
open Set Real Filter Topology MeasureTheory

/-- Vanishing small-height survival uniformly over drifts bounded from
below, from a countable family of strictly negative observations of
the limiting height at zero. No global path measurability is needed. -/
theorem parabolic_low_heights_from_crossing {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ → Ω → ℝ) (bm : ∀ t,Measurable (B t))
    (t : ℕ → ℝ) (tn : ∀ k,0≤t k) (L : ℝ)
    (cross : ∀ᵐ ω ∂P,∃ k,B (t k) ω-L*t k+(t k)^2/2<0)
    (x ℓ : ℕ → ℝ) (height : Tendsto x atTop (𝓝 0)) (drift : ∀ᶠ n in atTop,L≤ℓ n) :
    Tendsto (fun n => parabolicSurvival P B (x n) (ℓ n)) atTop (𝓝 0) := by
  let z (ω : Ω) (k : ℕ) := B (t k) ω-L*t k+(t k)^2/2
  let e (j : ℕ) := (1:ℝ)/((j:ℝ)+1)
  let E (j : ℕ) := ⋂ k : ℕ,{ω | -e j≤z ω k}
  have measurableE (j) : MeasurableSet (E j) :=
    MeasurableSet.iInter (fun k => measurableSet_le measurable_const (((bm _).sub_const _).add_const _))
  have anti : Antitone E := by
    intro i j ij ω ok
    apply mem_iInter.mpr
    intro k
    have g := mem_iInter.mp ok k
    change -e j≤z ω k at g
    apply le_trans _ g
    apply neg_le_neg
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (add_le_add_right (Nat.cast_le.mpr ij) 1)
  have limiting : Tendsto e atTop (𝓝 0) := by
    simpa only [e] using (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun j : ℕ => (1:ℝ)/(j+1)) atTop (𝓝 0))
  have empty : P (⋂ j,E j)=0 := by
    apply compl_mem_ae_iff.mp
    filter_upwards [cross] with ω hit
    obtain ⟨k,hk⟩ := hit
    have negative : 0 < -z ω k := neg_pos.mpr hk
    obtain ⟨j,hj⟩ := (limiting.eventually (gt_mem_nhds negative)).exists
    intro all
    have le : -e j≤z ω k := mem_iInter.mp (mem_iInter.mp all j) k
    linarith only [hj,le]
  have limit := tendsto_measure_iInter_atTop (μ:=P) (fun j => (measurableE j).nullMeasurableSet) anti ⟨0,measure_ne_top _ _⟩
  rw [empty] at limit
  have tail : Tendsto (fun j => P.real (E j)) atTop (𝓝 0) := by
    simpa only [ENNReal.toReal_zero] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp limit
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  obtain ⟨j,small⟩ := (tail.eventually (gt_mem_nhds ep)).exists
  have ej : 0<e j := by dsimp only [e]; positivity
  filter_upwards [height.eventually (gt_mem_nhds ej),drift] with n cheap slope
  by_cases start : 0<x n
  · let f (ω : Ω) (s : ℝ) := x n+B s ω-ℓ n*s+s^2/2
    let G := {ω | 0<sInf (f ω '' Ici 0)}
    have incl : G⊆E j := by
      intro ω good
      have bd : BddBelow (f ω '' Ici 0) := by
        by_contra no
        exact (ne_of_gt good) (Real.sInf_of_not_bddBelow no)
      apply mem_iInter.mpr
      intro k
      have obs := (show 0<sInf (f ω '' Ici 0) from good).trans_le (csInf_le bd ⟨t k,tn k,rfl⟩)
      have ht := mul_le_mul_of_nonneg_right slope (tn k)
      change -e j≤B (t k) ω-L*t k+(t k)^2/2
      dsimp only [f] at obs
      linarith only [ht,cheap,obs]
    rw [parabolicSurvival,if_pos start,Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg]
    exact (measureReal_mono (μ:=P) incl).trans_lt small
  · simpa only [parabolicSurvival,if_neg start,dist_self] using ep
end GTAll.Prescribed
